from pathlib import Path
import json
ROOT=Path(__file__).resolve().parent
def bits(n,m):return '['+', '.join('true' if n>>i&1 else 'false' for i in reversed(range(m)))+']'
for r in json.loads((ROOT/'subgroup-certificates.json').read_text()):
 h=r['h'];m=r['order_of_two'];f=int(r['minpoly'],16);pairs=r['pairs'];l,r0=pairs[0]
 v=['import BinaryResidues','', 'namespace A401119.BinarySubgroupCertificates',
    'open Lean.Grind A401119.BinaryResidues','variable {K : Type} [Field K] [IsCharP K 2]','',
    f'private def coeffs : List Bool := {bits(f,m)}',f'private def one : List Bool := {bits(1,m)}',
    '', 'set_option maxRecDepth 18000','set_option maxHeartbeats 9000000','',
    f'/-- The lower binary coefficients of the monic defining polynomial are {hex(f^(1<<m))}. -/',
    f'theorem group{h}_relations (x : K) (hx : x^{m}=eval x coeffs) :',
    '    '+' ∧ '.join([f'x^{h}=1']+[f'1+x^{r0}=x^{a}+x^{b}' for a,b in pairs[1:]])+' := by',
    '  have hlen : one.length=coeffs.length := by decide',
    '  have hone : eval x one=1 := by simp [one, eval, Semiring.pow_zero] <;> grind',
    '  refine ⟨'+', '.join('?_' for _ in pairs)+'⟩',
    f'  · exact power_eq_one x coeffs one hlen hx hone {h} (by decide)']
 for a,b in pairs[1:]:
  v += [f'  · simpa [Semiring.pow_zero] using power_pair_eq x coeffs one hlen hx hone 0 {r0} {a} {b} (by decide)']
 v+=['',f'#print axioms group{h}_relations','end A401119.BinarySubgroupCertificates','']
 (ROOT/f'BitOrder{h}.lean').write_text('\n'.join(v))
