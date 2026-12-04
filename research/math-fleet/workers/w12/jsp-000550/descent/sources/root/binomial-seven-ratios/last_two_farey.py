from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'arch-height'))
from farey import classify
out=[classify(3,4,10**13),classify(1,3,10**13)]
assert [r['positive_center_solutions'] for r in out]==[[(17,18)],[]]
print(json.dumps(out,indent=2))
