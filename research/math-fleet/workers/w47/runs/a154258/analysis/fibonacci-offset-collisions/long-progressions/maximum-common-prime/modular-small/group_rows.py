"""Put the six independently kernel-reduced slices and their row theorem in one Lean module."""
from pathlib import Path
import sys

directory = Path(sys.argv[1])
namespace = 'A154258.MaximumCommonPrime.Positive'
for row in range(91):
    path = directory / f'PositiveMaskRow{row:02}.lean'
    row_source = path.read_text()
    if row_source.startswith('import PositiveMaskSlices\n'):
        continue
    header = ['import PositiveMaskSlices', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 200000',
              f'namespace {namespace}']
    declarations = ['\n'.join(header)]
    for part in range(6):
        fragment = (directory / f'PositiveMaskR{row:02}C{part}.lean').read_text()
        declarations.append(fragment.split('theorem mask_', 1)[1].split(f'end {namespace}', 1)[0].rstrip())
        declarations[-1] = 'theorem mask_' + declarations[-1]
    declarations.append(row_source.split(f'namespace {namespace}\n', 1)[1])
    path.write_text('\n\n'.join(declarations))
