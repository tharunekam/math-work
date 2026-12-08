from pathlib import Path
from itertools import product
from sympy import factorint
caps=[1,1303,3301,3361,1303*3301,1303*3361,3301*3361,1303*3301*3361]
ks=sorted({2**b*41**c*a for a in caps for b in range(1,16) for c in range(3) if 2**b*41**c*a<36258})
qs=[8191,262111,524221,1048447,2096893]
factor=[]; possible=[]
for q in qs:
 row=[]; okay=[]
 for k in ks:
  p=k*q-1
  f=min(factorint(p))
  if p>18128 and f==p: okay.append(p)
  row.append(f if f<p else 0)
 factor.append(row); possible.append(okay)
rows=lambda ls:'\n'.join('  | '+str(i)+' => '+str(r) for i,r in enumerate(ls))
print('candidate lists',possible)
s='''import Init

namespace Supplier8191

def anchors (j : Fin 8) : Nat :=
  #[CAPS][j.val]?.getD 0

def child (i : Fin 5) : Nat := #[QS][i.val]?.getD 0
def keys : List Nat := KEYS

def candidates (i : Fin 5) : List Nat :=
  match i.val with
CASES
  | _ => []

private def witnessRow (i : Fin 5) : List Nat :=
  match i.val with
ROWS
  | _ => []

private theorem anchor_pos : ∀ j : Fin 8, 0 < anchors j := by decide +kernel
private theorem tableKeys : ∀ (j : Fin 8) (b : Fin 16) (c : Fin 3),
    (1 ≤ b.val ∧ 2^b.val*41^c.val*anchors j < 36258) →
    2^b.val*41^c.val*anchors j ∈ keys := by decide +kernel

theorem key {k b c : Nat} (j : Fin 8) (hb : 1≤b)
    (form : k = 2^b*41^c*anchors j) (hk : k<36258) : k ∈ keys := by
  have hu : 0 < 2^b := Nat.pow_pos (by decide)
  have hv : 0 < 41^c := Nat.pow_pos (by decide)
  have high : 2^b*41^c ≤ k := form ▸ Nat.le_mul_of_pos_right _ (anchor_pos j)
  have h1 : 2^b ≤ k := Nat.le_trans (Nat.le_mul_of_pos_right _ hv) high
  have h2 : 41^c ≤ k := Nat.le_trans (Nat.le_mul_of_pos_left _ hu) high
  have bx : b<16 := by
    by_contra! h
    have x : 2^16 ≤ 2^b := Nat.pow_le_pow_right (by decide) h
    omega
  have cx : c<3 := by
    by_contra! h
    have x : 41^3 ≤ 41^c := Nat.pow_le_pow_right (by decide) h
    omega
  rw [form]
  exact tableKeys j ⟨b,bx⟩ ⟨c,cx⟩ ⟨hb,form ▸ hk⟩

private def witness (i : Fin 5) (k : Nat) : Nat :=
  (witnessRow i)[keys.idxOf k]?.getD 0

private theorem checked : ∀ i : Fin 5, keys.all (fun k =>
    let p := k*child i-1
    let d := witness i k
    decide (p≤18128 ∨ p ∈ candidates i ∨ (1<d ∧ d<p ∧ p%d=0))) = true := by
  decide +kernel

/-- Complete for the small multipliers. Surviving primes are listed; each
excluded composite has an independently checked proper divisor. -/
theorem classify {p k b c : Nat} (i : Fin 5) (j : Fin 8) (hb : 1≤b)
    (eqp : p+1=k*child i) (eqk : k=2^b*41^c*anchors j)
    (large : 18128<p) (prime : ∀ d, 1<d → d<p → p%d≠0) :
    36258≤k ∨ p ∈ candidates i := by
  by_cases hk : k<36258
  · have he := List.all_eq_true.mp (checked i) k (key j hb eqk hk)
    have hsize : k*child i-1=p := by omega
    simp only [decide_eq_true_eq,hsize] at he
    rcases he with h|h|⟨h1,h2,h3⟩
    · omega
    · exact Or.inr h
    · exact (prime _ h1 h2 h3).elim
  · omega

end Supplier8191
'''
s=s.replace('CAPS',', '.join(map(str,caps))).replace('QS',', '.join(map(str,qs))).replace('KEYS',str(ks)).replace('CASES',rows(possible)).replace('ROWS',rows(factor))
s=s.replace('    by_contra! h\n    have x : 2^16','    apply Nat.lt_of_not_ge\n    intro h\n    have x : 2^16').replace('    by_contra! h\n    have x : 41^3','    apply Nat.lt_of_not_ge\n    intro h\n    have x : 41^3')
Path(__file__).with_name('supplier_candidates.lean').write_text(s)
