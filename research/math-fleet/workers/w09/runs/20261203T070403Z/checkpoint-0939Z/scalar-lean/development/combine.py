from pathlib import Path
import time
here=Path(__file__).resolve().parent
files = [here/name for name in ['ScalarBounds.lean','Binomial.lean','Calls.lean','ScalarOrder.lean','ChooseBridge.lean','PolynomialFace.lean','ConvexOrder.lean'] if (here/name).exists()]
headers = []
parts = []
for f in files:
    lines=f.read_text().splitlines()
    imports=[s for s in lines if s.startswith('import Mathlib.')]
    headers.extend(s for s in imports if s not in headers)
    parts.extend(s for s in lines if not s.startswith('import '))
    parts.extend(['',''])
(here/'Combined.lean').write_text('\n'.join(parts)+'\n')
(here/'ScalarBase.lean').write_text('\n'.join(headers)+'\n'+'\n'.join(parts)+'\n')
(here/'dev.version').write_text(str(time.time_ns()))
