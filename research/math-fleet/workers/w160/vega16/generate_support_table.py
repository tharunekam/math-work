"""Encode the explicit 16-to-8 maps into a small, kernel-replayable Lean table."""
import json
from pathlib import Path
from model import adjacent
p=Path(__file__).resolve().parent
d=json.loads((p/'support-homomorphisms.json').read_text())
entries=[]
for rec in d['maximal_homomorphic_masks']:
    mask,phi=rec['mask'],rec['phi']
    assert all(not adjacent(i,j) or adjacent(phi[i],phi[j]) for i in range(16)
        for j in range(16) if mask>>i&1 and mask>>j&1)
    e=mask+sum(v<<(16+3*j) for j,v in enumerate(phi))
    assert e%65536==mask and all(e>>(16+3*j)&7==v for j,v in enumerate(phi))
    entries.append(e)
groups=[entries[i:i+8] for i in range(0,len(entries),8)]
s="""import SupportFold
import Mathlib.Data.Fin.VecNotation

/-! Each word records a 16-bit support and sixteen three-bit vertex images. -/
namespace W160DefectTransfer.SupportTable

open W160CoreCircle W160VegaRounding

def slot : V → ℕ
  | .inl p => p.val
  | .inr t => 8+t.val

def covered (e : ℕ) (x : V) : Bool := e.testBit (slot x)

def image (e : ℕ) (x : V) : C :=
  ⟨(e >>> (16+3*slot x)) % 8, Nat.mod_lt _ (by decide)⟩

def Valid (e : ℕ) : Prop :=
  ∀ x y : V, covered e x = true → covered e y = true →
      adj x y → coreRel (image e x) (image e y)

instance (e : ℕ) : Decidable (Valid e) := by
  unfold Valid
  infer_instance

def accepts (e : ℕ) : Bool := decide (Valid e)

"""
for i,g in enumerate(groups):
    s+=f'def rows{i} : List ℕ := ['+', '.join(map(str,g))+']\n'
    s+=f'set_option maxRecDepth 10000 in\nset_option maxHeartbeats 2000000 in\ntheorem sound{i} : rows{i}.all accepts = true := by decide +kernel\n\n'
n=len(groups)
s+=f'def groups : Fin {n} → List ℕ := !['+', '.join(f'rows{i}' for i in range(n))+']\n\n'
s+=f'theorem groups_sound (k : Fin {n}) : (groups k).all accepts = true := by\n'
s+='  fin_cases k\n'+''.join(f'  · exact sound{i}\n' for i in range(n))
s+='''
theorem sparse_mask_of_table_entry (w : V → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hn : (∑ z, w z) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) →
      (∑ x ∈ I, w x) < 2/5)
    (k : Fin N) (e : ℕ) (he : e ∈ groups k)
    (hcover : ∀ x, 0 < w x → covered e x = true) :
    ∃ (K : Finset V) (j : V), j ∉ K ∧
      (∑ x ∈ K, w x) ≤ 1/2 ∧ 1/2 - (∑ x ∈ K, w x) ≤ w j ∧
      25 * energy (choose w K j) ≤ 1 := by
  have hreject := List.all_eq_true.mp (groups_sound k) e he
  have hv : Valid e := of_decide_eq_true hreject
  apply sparse_mask_of_support_fold (image e) w hw hn hind
  intro x y hxy hx hy
  exact hv x y (hcover x hx) (hcover y hy) hxy

end W160DefectTransfer.SupportTable
'''.replace('Fin N',f'Fin {n}')
(p/'SupportTable.lean').write_text(s)
