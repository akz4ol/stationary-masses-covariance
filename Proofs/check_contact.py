"""Recheck the sample from the determinant defining the family, with no libraries."""
from itertools import permutations, product
from math import prod
p=37
a,b=15,30
c=1-a-b
def determinant(rows):
    n=len(rows)
    return sum((-1)**sum(s[j]>s[k] for k in range(n) for j in range(k))*
        prod(rows[i][s[i]] for i in range(n)) for s in permutations(range(n)))%p
def values(t):
    x=(c,c*t,-a-b*t)
    m=(a,b,c)
    V,J=(sum(k*y**d for k,y in zip(m,x)) for d in [2,3])
    T=sum(x[j]*x[j-1] for j in range(3))
    B=[k*(J*(V-y*y)+2*V*(V+T)*y) for k,y in zip(m,x)]
    def F(i,j,k):
        l,r,n=a*b+i,a*c+j,b*c+k
        A=((a-l-r,l,r),(l,b-l-n,n),(r,n,c-r-n))
        return determinant([m,[m[h]*x[h]**2 for h in range(3)],
                       [A[0][h]*B[1]-A[1][h]*B[0] for h in range(3)]])
    return [F(int(i==0),int(i==1),int(i==2)) for i in range(3)]
roots=[2,4,5,15,28,30,36]
pts=[0,1,3,6,7]
assert [j for j in range(p) if values(j)[0]==0]==roots
assert all(values(j)[1] for j in roots)
def interpolate(y,t):
    return sum(y[i]*prod((t-k)*pow(j-k,-1,p) for k in roots if k!=j)
        for i,j in enumerate(roots))%p
def test(e):
    y=[v*values(r)[1] for r,v in zip(roots,e)]
    rows=[]
    for t in pts:
        A,B,C=values(t)
        D=interpolate(y,t)
        rows.append([A*A,A*B,A*C,A*D,D*D-B*B])
    return determinant(rows)
fixed=[test((1,)+s) for s in product((1,-1),repeat=6)]
assert fixed[0]==0 and all(fixed[1:])
all_signs=[test(s) for s in product((1,-1),repeat=7) if abs(sum(s))<7]
assert all(all_signs)
print('37, 15, 30. Roots and q values', [(i,values(i)[1]) for i in roots])
print('126 ordered signs, product',prod(all_signs)%37,'mod 37')
print('63 signs up to negation, first sign fixed, product',prod(fixed[1:])%37,'mod 37')

# The degree bound is seven. Checking eight evaluations per row certifies the table.
rows = [[8,12,34,3,27,28,21,10], [32,10,25,7,29,1,23,27], [7,15,33,29,3,19,25,0]]
for t in range(8):
    assert [sum(c*t**j for j,c in enumerate(row))%p for row in rows] == values(t)
assert determinant([r[-2:] for r in rows[:2]]) == 4
assert prod(all_signs)%p == 36 and prod(fixed[1:])%p == 1
print('PASS coefficient table and leading minor')
