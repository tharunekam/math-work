"""Produce a standalone Lean 4.33.1 computational replay from the pinned W43 sources."""
import sys,re
from pathlib import Path
base=Path(sys.argv[1])
here=Path(__file__).resolve().parent
files=[base/'optimized/SevenArith.lean',base/'proof_composition/FermatCore.lean',base/'optimized/SevenFixedData.lean']
if sys.argv[2]=='full':
    files.extend([base/'proof_composition/sharp/strong_staging/SevenFixedStrongData.lean',base/'proof_composition/sharp/strong_staging/SharpFixedPacking.lean',here/'Fixed5Boundary.lean',here/'Fixed5Full.lean'])
else:
    files.append(here/'FixedFivePartition.lean')
out=['import Mathlib.Data.Nat.BinaryRec\n\n/- Numerical checker replay for fixed anchor 5. W43 precursor 95984cf19e2e7654163d313ff5c97a2a0fbfc29e. -/\n']
for path in files:
    out.append('-- '+path.name+'\n'+re.sub(r'^import [^\n]+\n','',path.read_text(),flags=re.M))
Path(sys.argv[3]).write_text('\n'.join(out))
