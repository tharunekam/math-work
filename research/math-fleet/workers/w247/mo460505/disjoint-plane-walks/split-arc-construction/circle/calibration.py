"""Produce positive orbital cover instances from the three checked 39-pencil tables."""
import json
from pathlib import Path
d = Path(__file__).resolve().parent.parent
for i,p in enumerate(sorted(d.glob('c13-arc-classes-*-?.json'))):
    rows = json.loads(p.read_text())['classes']
    print(1000+i,13)
    for j in range(13):
        print(*rows[3*j],*rows[3*j+1],*rows[3*j+2])
