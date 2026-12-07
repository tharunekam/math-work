"""Produce finite witnesses and individually kernel-checkable Lean source groups."""
import argparse
import json
from pathlib import Path


def fibonacci_shifts(maximum):
    fib = [0, 1]
    while fib[-1] <= maximum:
        fib.append(fib[-1] + fib[-2])
    stamps = {}
    for s in range(2, len(fib)):
        for t in range(2, len(fib)):
            h = fib[s] + fib[t]**2
            if h <= maximum and (fib[s] % 2 or fib[t] % 2):
                stamps.setdefault(h, (s, t))
    return sorted(stamps.items())


def least_divisor(x):
    d = 2
    while d*d <= x:
        if x % d == 0:
            return d
        d += 1
    return x


def classify():
    shifts = fibonacci_shifts(1157)
    rows = []
    for n in range(1158):
        witnesses = {}
        for h, (s,t) in shifts:
            r = n-h
            if r < 3:
                break
            if r % 2:
                witnesses.setdefault(least_divisor(r), (h,s,t))
        rows.append(sorted((q,h,s,t) for q,(h,s,t) in witnesses.items()))
    return rows


def emit(out):
    rows = classify()
    least15_last = max(n for n,row in enumerate(rows) if len(row)<15)
    large_last = max(n for n,row in enumerate(rows) if not any(q>=53 for q,*_ in row))
    assert least15_last==1070 and large_last==54
    record = {
        'lastFailure15': least15_last, 'lastFailure53Rough': large_last,
        'lastFailure15Witnesses': rows[least15_last], 'witnessesAt1157': rows[1157],
        'lastFailuresByParity': [
            { 'parity': p, 'fifteen': max(n for n in range(p,1158,2) if len(rows[n])<15),
              'fiftyThree': max(n for n in range(p,1158,2) if not any(q>=53 for q,*_ in rows[n])) }
            for p in [0,1]
        ]
    }
    (out/'least-factor-thresholds.json').write_text(json.dumps(record,indent=2)+'\n')
    units = []
    for a in range(1071,1158,4):
        b = min(a+4,1158)
        name = f'LeastWitness{a}'
        units.append((name,a,b))
        data = []
        for n in range(a,b):
            data.extend(f'(({h},{s},{t}),{q})' for q,h,s,t in rows[n][:15])
        source = f'''module

prelude
public import CoreSmallTrial
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
namespace A154258.ResidueCertificate.Core.{name}
private def data : Array FactorStamp := #[{','.join(data)}]
private def stamp (u : Fin {b-a}) (i : Fin 15) := data[u.val*15+i.val]!
private theorem facts : ∀ u : Fin {b-a}, TrialRow 15 ({a}+u.val) 142132 (stamp u) := by decide +kernel
theorem covered (n : Nat) (lo : {a} ≤ n) (hi : n < {b}) : HasDistinctLeast 15 n 142132 := by
  let u : Fin {b-a} := ⟨n-{a},by omega⟩
  have eq : {a}+u.val=n := by dsimp [u]; omega
  exact eq ▸ distinctLeast_of_trial (show {a}+u.val<35*35 by omega) (stamp u) (facts u)
#print axioms covered
end A154258.ResidueCertificate.Core.{name}
'''
        (out/(name+'.lean')).write_text(source)
    source = 'module\n\nprelude\n' + ''.join('public import '+name+'\n' for name,_,_ in units)
    source += '''import Init.RCases
@[expose] public section
set_option autoImplicit false
namespace A154258.ResidueCertificate.Core
/-- The finite interval extends the avoidance-derived cutoff from 1158 to 1071. -/
theorem fifteen_least_from_1071
    (tail : ∀ n, 1158 ≤ n → AvoidsWithin 14 n 142132)
    (n : Nat) (lo : 1071 ≤ n) : HasDistinctLeast 15 n 142132 := by
'''
    for name,a,b in units:
        source += f'  rcases Classical.em (n < {b}) with h{a} | h{a}\n  · exact {name}.covered n (by omega) h{a}\n'
    source += '''  exact distinctLeast_of_avoid (tail n (by omega))
#print axioms fifteen_least_from_1071
end A154258.ResidueCertificate.Core
'''
    (out/'LeastWitnessCutoff.lean').write_text(source)


if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('output',type=Path)
    args = parser.parse_args()
    args.output.mkdir(exist_ok=True,parents=True)
    emit(args.output)
