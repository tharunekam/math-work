"""Emit standalone kernel checks for the three normalized model matrices in both orientations."""
from pathlib import Path
import sys
from model_witness import UPSTREAM_BLOB, load_registered, model_rows, normalized

root = Path(__file__).resolve().parent
models = load_registered(sys.argv[1])
helper = (root / 'PositiveWitness.lean').read_text().split('#print axioms CageWitness.sound')[0]

def vec(xs):
    return '#v[' + ','.join(str(x) for x in xs) + ']'

print(helper)
print('-- Registered reduction blob', UPSTREAM_BLOB)
print('namespace CageWitness.Examples\nopen Finset\nset_option maxRecDepth 100000\nset_option maxHeartbeats 2000000')
for field in ('b','c'):
    print(f"def {field} : Fin 3 → Vector (Fin 35) 35 := ![" + ',\n  '.join(vec(m[field]) for m in models) + ']')
for model in models:
    for flip in (False, True):
        R,w=normalized(model_rows(model), model['t'], flip)
        ns='T'+str(model['t'])+('Transpose' if flip else 'Direct')
        print('\nnamespace', ns)
        f=str(flip).lower()
        for nm in ('p','l'):
            v=w[nm]; inv=[v.index(i) for i in range(len(v))]
            for name,vs in ((nm,v),('inv'+nm.upper(),inv)):
                print(f'def {name} : Fin 35 → Fin 35 := ({vec(vs)} : Vector (Fin 35) 35).get')
        masks=[sum(2**i for i,yes in enumerate(row) if yes) for row in R]
        print('def rows : Vector Nat 35 :=',vec(masks))
        print('def R (x y : Fin 35) : Bool := (rows.get x).testBit y.val')
        print(f'theorem witness : Checks b c R {model["t"]} {f} p invP l invL := by decide +kernel')
        print('theorem normalized : ∀ (x : Fin 35) (j : Fin 3), R x ⟨j.val, by omega⟩ = true ↔')
        print('    x.val = 0 ∨ x.val = 2*j.val+1 ∨ x.val = 2*j.val+2 := by decide +kernel')
        print('theorem cubic : (∀ x, (univ.filter (fun y => R x y = true)).card = 3) ∧')
        print('    (∀ y, (univ.filter (fun x => R x y = true)).card = 3) := by decide +kernel')
        print(f'end {ns}')
print('end CageWitness.Examples')
print('#print axioms CageWitness.sound')
for m in models:
    for suffix in ('Direct','Transpose'):
        for theorem in ('witness','normalized','cubic'):
            print(f'#print axioms CageWitness.Examples.T{m["t"]}{suffix}.{theorem}')
