from pathlib import Path as P
import hashlib,json,subprocess as sp,os,sys,re,concurrent.futures as cf,time,shutil
os.chdir(P(__file__).resolve().parent)
os.umask(0o077)
def require(test,msg):
 if not test: raise SystemExit(msg)
def read(*a):return sp.check_output(a,text=True).strip()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
out=P(sys.argv[1]).resolve()
out.mkdir(mode=0o700)
lib=out/'lib'
lib.mkdir()
logs=out/'logs'
logs.mkdir()
offline=os.getenv('RUNTIME')
if offline:
 runtime=P(offline).resolve()
 require((runtime/'lake-manifest.json').read_bytes()==P('lake-manifest.json').read_bytes(),'runtime lock mismatch')
 lean=runtime/'lean/bin/lean'
else:
 lean=P(read('lean','--print-prefix'))/'bin/lean'
version=read(lean,'--version')
require('819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version,version)
print(version)
pkg=runtime/'packages' if offline else P(os.getenv('PACKAGES','.lake/packages')).resolve()
paths=[lib]
for p in reversed(json.loads(P('lake-manifest.json').read_text())['packages']):
 base=pkg/p['name']
 if not offline:
  require(not read('git','-C',base,'status','--porcelain','--untracked-files=no'),p['name']+' modified')
  require(read('git','-C',base,'rev-parse','HEAD')==p['rev'],p['name'])
 path=base/'.lake/build/lib/lean'
 if p['name']=='Cli':continue
 require(path.is_dir(),str(path))
 paths.append(path)
 print(p['name'],p['rev'])
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS='1')
env.pop('LEAN_SRC_PATH',None)
def run(name,*args):
 with (logs/(name+'.log')).open('wb') as f:
  ret=sp.run([lean,*args],env=env,stdout=f,stderr=sp.STDOUT)
 if ret.returncode:
  print((logs/(name+'.log')).read_text()[-1800:])
  raise RuntimeError(name)
mods={}
for line in P('modules.tsv').read_text().splitlines():
 m,s,h=line.split('\t')
 require(sha(P(s))==h,s)
 mods[m]=P(s)
require(len(mods)==340,'module count')
deps={m:set(re.findall(r'^import\s+(\S+)',p.read_text(),re.M)) & mods.keys() for m,p in mods.items()}
def build(m):
 p=mods[m];root=P('.') if m.startswith('PhyLean') else p.parent
 obj=lib/(m.replace('.','/')+'.olean')
 obj.parent.mkdir(exist_ok=True,parents=True)
 run(m,'-DwarningAsError=true','-R',root,'-o',obj,p)
 require(obj.is_file(),m)
done=set(); jobs={}
from functools import lru_cache
@lru_cache(None)
def depth(m):return 1+max((depth(k) for k,v in deps.items() if m in v),default=0)
workers=int(os.getenv('JOBS','5'))
start=time.monotonic()
with cf.ThreadPoolExecutor(workers) as pool:
 while len(done)<len(mods):
  ready=[m for m in mods if m not in done and m not in jobs.values() and deps[m]<=done]
  for m in sorted(ready,key=depth,reverse=True)[:workers-len(jobs)]: jobs[pool.submit(build,m)]=m
  require(jobs,'dependency cycle')
  for job in cf.wait(jobs,return_when=cf.FIRST_COMPLETED).done:
   job.result();m=jobs.pop(job);done.add(m)
   print(len(done),m,round(time.monotonic()-start,1),flush=True)
print('PASS clean compile',len(done))


run('claims','-DwarningAsError=true','Claims.lean')
audit=(logs/'claims.log').read_text()
expected=re.findall(r'^#print axioms (\S+)',P('Claims.lean').read_text(),re.M)
seen=[]
for name,ax in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",audit,re.M):
 require(set(ax.split(', ')) <= {'propext','Classical.choice','Quot.sound'},name+' '+ax)
 seen.append(name)
require(seen==expected and len(set(expected))==len(expected) and len(seen)>=80,'axiom audit')
print('PASS',len(seen),'result statements and axiom sets')
run('replay','--run','Replay.lean',*mods)
r=(logs/'replay.log').read_text()
excluded={l.split()[2] for l in r.splitlines() if l.startswith('compilerExcluded')}
require(excluded=={'PhyLean.Chain.Jacobi.shoot._unsafe_rec','HeightCount.newDeg._unsafe_rec'},'unexpected exclusions')
require(r.splitlines()[-1].startswith(f'PASS {len(mods)} modules,'),'kernel replay')
for p in logs.glob('*.log'):
 require('sorryAx' not in p.read_text(),str(p))
(out/'PASS').write_text(r.splitlines()[-1]+'\n')
print(r.splitlines()[-1])
