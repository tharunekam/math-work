"""Return candidate pairs still requiring a direct six-input witness."""
import csv
from pathlib import Path
import sys

inventory, certificates=map(Path,sys.argv[1:])
with certificates.open() as file:
    verified={(int(row['s']),int(row['r'])) for row in csv.DictReader(file) if row['status']=='6'}
for line in inventory.read_text().splitlines():
    s,r,d,si,ri=map(int,line.split())
    if (s,r) not in verified and (si,ri) not in verified:
        print(line)
