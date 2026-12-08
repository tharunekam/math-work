import json
from pathlib import Path
base = Path(__file__).resolve().parent
five = json.loads((base/'pair-dyadic.json').read_bytes())
six = base/'../../../rank-six-shorter/paired'
tips = json.loads((six/'words.json').read_bytes())['tips']
for i, row in enumerate(five):
    for z in row['rows']:
        if z['kind'] == 'sibling':
            print(5,i,z['j'],z['j2'],z['firstK'],z['lastK'],len(row['tips']),*row['tips'])
for line in (six/'cases.txt').read_text().splitlines():
    j,m,h,a,b = map(int,line.split())
    if h == 1 and (j,m) in {(4,16),(4,64),(16,64)}:
        print(6,0,j,m,a,b,len(tips),*tips)
