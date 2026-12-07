set -eu
cd /tmp/w9061584-formal
python3 - <<'PY'
from pathlib import Path
s=Path('W9061584/BranchSound.lean').read_text().replace('import W9061584.PrimeTable\n','')
a=s.index('private theorem scan_barrier');b=s.index('/-- A successful',a)
s=s[:a]+s[b:]
args='(scan_barrier : ∀ p, p.Prime → PrimeBarrier p) (primeAt_prime : ∀ {i : ℕ}, i < primes.size → (primeAt i).Prime) '
for h in ('primeScan_rest','branch_hit'):
 s=s.replace('theorem '+h+' {n','theorem '+h+' '+args+'{n')
s=s.replace('  primeScan_rest h P','  primeScan_rest scan_barrier primeAt_prime h P')
Path('BranchStandalone.lean').write_text(s)
PY
m=/tmp/w9061574-modules;L=$(cat /tmp/w9061574-lake-path);export PATH="$(dirname "$L"):$PATH" LEAN_PATH="$PWD:$m:$(cat "$m/pinned-lean-path")"
lean -j1 -M 13500 -o BranchStandalone.olean BranchStandalone.lean