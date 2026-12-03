"""Prepare a private development batch to amortize cold Lean imports."""
from pathlib import Path
import sys
own = Path(__file__).resolve().parent.parent
mods = sys.argv[1:] or ['H2Assembly', 'FourEndpoint', 'MuirheadTransfer', 'MuirheadBalance',
                        'OriginalReduction', 'DenseScalar', 'DenseDouble', 'DenseMoments']
headers, bodies = [], []
for mod in mods:
    lines = (own / (mod + '.lean')).read_text().splitlines()
    imports = [line for line in lines if line.startswith('import ')]
    for line in imports:
        if line.split()[1] not in mods and line not in headers:
            headers.append(line)
    bodies += [f'/- Source {mod}.lean -/', *(line for line in lines if not line.startswith('import '))]
(own / 'dev/Batch.lean').write_text('\n'.join(headers + bodies) + '\n')
