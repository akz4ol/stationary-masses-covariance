#!/bin/sh
set -eu
umask 077
cd "$(dirname "$0")"
python3 -B - <<'PY'
from pathlib import Path
import hashlib
for line in Path('SHA256SUMS').read_text().splitlines():
    digest,name=line.split('  ',1)
    if hashlib.sha256(Path(name).read_bytes()).hexdigest()!=digest:
        raise SystemExit('Changed input '+name)
print('PASS package checksums')
PY
python3 -B check_contact.py
if [ -z "${RUNTIME:-}" ] && [ -z "${PACKAGES:-}" ]; then
    echo "Set RUNTIME or PACKAGES to an absolute path as described in README.md" >&2
    exit 1
fi
python3 -B -u build.py "${1:-verification}"
