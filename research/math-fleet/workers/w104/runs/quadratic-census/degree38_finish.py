"""Run the final degree-38 searches and assemble the certified six-point rows."""
import csv
from pathlib import Path
import subprocess
import sys

out = Path(sys.argv[1])
inventory = out / 'residual.tsv'
others = out / 'other.tsv'
with inventory.open() as rows, others.open('w') as rest:
    for row in rows:
        r = int(row.split()[1])
        if r & (r - 1):
            rest.write(row)

for program, arguments, name in [
    ('norm_collision', [19, '0x27', inventory], 'norm.csv'),
    ('lowmem_collision', [19, '0x27', others, 22, 30_000_000, 0], 'other.csv'),
]:
    with (out / name).open('w') as dest:
        subprocess.run([str((out / program).resolve()), *map(str, arguments)], stdout=dest, check=True)
rows = []
for name in ['norm.csv', 'other.csv']:
    with (out / name).open() as f:
        table = csv.DictReader(f)
        header = table.fieldnames
        rows.extend(table)
rows.sort(key=lambda row: (int(row['s']), int(row['r'])))
assert len(rows) == 372 and all(row['status'] == '6' for row in rows)
with (out / 'final.csv').open('w') as f:
    w = csv.DictWriter(f, fieldnames=header, lineterminator='\n')
    w.writeheader()
    w.writerows(rows)
