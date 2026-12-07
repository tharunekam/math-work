from pathlib import Path
import json,sys
d=Path(__file__).resolve().parent
data=json.loads(Path(sys.argv[1]).read_text())
s=(d/'Header.txt').read_text()+'\n'
for row in data['cases']:
    i=row['outdegree'];a,b,c,e=row['t_cubic'];h=row['scale']
    assert b%3==c%3==0
    s+=f'theorem row{i:02d} (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :\n    0 ≤ bin {a} ({b//3}) ({c//3}) ({e}) x y := by\n'
    s+=f'  refine descaling _ _ _ _ {h} (by decide) ?_ x y hx hy\n'
    s+='  intro u v hu hv\n  apply certificate _ _ _ _ u v hu hv <;> decide\n\n'
s+='end FleetHelpers.HereditaryOne\n\n'+''.join(f'#print axioms FleetHelpers.HereditaryOne.row{i:02d}\n'for i in range(18))
(d/'Cases.lean').write_text(s)
