"""Join the original packed cells to all 64 certified orbit-mass simplices."""
import json,lzma,sys
from pathlib import Path
from emit_cells import TICKS,pack,vector
cert,poly,out=map(Path,sys.argv[1:]);data=json.loads(lzma.decompress(cert.read_bytes()));p=json.loads(poly.read_bytes());out.mkdir(parents=True,exist_ok=True)
groups=data['groups'];group=[next(i for i,s in enumerate(groups) if v in s) for v in range(11)]; sizes=[len(groups[i]) for i in group]; representatives=[g[0] for g in groups]; gs=[len(g) for g in groups]
weights=[pack([TICKS*q[i]//(sum(q)*len(groups[i])) for i in group]) for q in data['vertices']]
roots=[vector([weights[i] for i in simplex]) for simplex in data['simplices']]
s='''import HeavyMesh
import ReflectionHalf
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace W9061605Reflection
open scoped BigOperators
open W9061605Half (V Cell rel digit value)
open W160ClosedMesh W160SpanIntegers
'''
s+='def group : V → X := '+vector(group)+'\ndef divisor : V → ℕ := '+vector(sizes)+'\n'
s+='def representative : X → V := '+vector(representatives)+'\ndef multiplicity : X → ℕ := '+vector(gs)+'\n'
s+='def rootArray : Array Cell := #['+','.join(roots)+']\ndef rootCell (k : Fin 64) : Cell := rootArray[k.val]!\n'
s+='''noncomputable def weight (u : X → ℝ) (x : V) : ℝ := u (group x) / divisor x
noncomputable def totals (w : V → ℝ) (g : X) : ℝ := multiplicity g * w (representative g)
def independent (s : V → Bool) : Prop := ∀ i j, s i = true → s j = true → ¬rel i j
instance (s : V → Bool) : Decidable (independent s) := by unfold independent; infer_instance
def selected (m : ℕ) (v : V) : Bool := m.testBit v.val

theorem rootTick : ∀ (k : Fin 64) (i : X) (x : V),
    (digit (rootCell k i) x : ℤ) * divisor x = 384 * vertices (archived k i) (group x) := by decide +kernel

theorem rootValue (k : Fin 64) (i : X) (x : V) : value (rootCell k i) x =
    ((vertices (archived k i) (group x) : ℝ) / 60) / divisor x := by
  have hd : (divisor x : ℝ) ≠ 0 := by
    exact_mod_cast (show divisor x ≠ 0 from (by decide +kernel : ∀ v : V, divisor v ≠ 0) x)
  have h : (digit (rootCell k i) x : ℝ) * divisor x = 384 * (vertices (archived k i) (group x) : ℝ) := by
    exact_mod_cast rootTick k i x
  unfold value
  rw [div_div]
  apply (div_eq_div_iff (by norm_num) (mul_ne_zero (by norm_num) hd)).2
  linarith

theorem genuine_rows (u : X → ℝ) (hu : ∀ i, 0 ≤ u i) (hn : (∑ i, u i) = 1)
    (hind : ∀ s : V → Bool, independent s → (∑ x, if s x then weight u x else 0) ≤ 2/5) : good u := by
  intro h
  fin_cases h
'''
for i,m in enumerate(p['masks']):
 if m is None:s+=f'  · have h := hu {i}\n    norm_num [row, point, rows, Fin.sum_univ_succ] <;> linarith\n'
 else:s+=f'  · have h := hind (selected {m}) (by decide +kernel)\n    have hsum := hn\n    norm_num [Fin.sum_univ_succ, weight, selected, group, divisor] at h hsum\n    norm_num [Fin.sum_univ_succ, row, point, rows] <;> linarith\n'
s+='''
theorem sparse_of_cells (cells : ∀ k : Fin 64, W9061605Half.Good (rootCell k))
    (u : X → ℝ) (hu : ∀ i, 0 ≤ u i) (hn : (∑ i, u i) = 1)
    (hind : ∀ s : V → Bool, independent s → (∑ x, if s x then weight u x else 0) ≤ 2/5) :
    ∃ h : V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ weight u x) ∧ (∑ x, h x) = 1/2 ∧ W160Interpolation.edge rel h h ≤ 1/25 := by
  obtain ⟨k,a,ha,hs,hw⟩ := heavy_mesh u (genuine_rows u hu hn hind) hn
  apply cells k (weight u)
  refine ⟨a, ha, hs, ?_⟩
  intro x
  simp_rw [rootValue]
  unfold weight
  rw [← hw (group x), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sparse_for_reflection_of_cells (cells : ∀ k : Fin 64, W9061605Half.Good (rootCell k))
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hn : (∑ x, w x) = 1)
    (fixed : ∀ x y, group x = group y → w x = w y)
    (hind : ∀ s : V → Bool, independent s → (∑ x, if s x then w x else 0) ≤ 2/5) :
    ∃ h : V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ w x) ∧ (∑ x, h x) = 1/2 ∧ W160Interpolation.edge rel h h ≤ 1/25 := by
  have hrep : ∀ x : V, group (representative (group x)) = group x := by decide +kernel
  have hmult : ∀ x : V, multiplicity (group x) = divisor x := by decide +kernel
  have hweight : weight (totals w) = w := by
    funext x
    have hd : (divisor x : ℝ) ≠ 0 := by
      exact_mod_cast (show divisor x ≠ 0 from (by decide +kernel : ∀ v : V, divisor v ≠ 0) x)
    simp only [weight, totals, hmult, fixed _ _ (hrep x)]
    field_simp <;> ring
  have hnon (i : X) : 0 ≤ totals w i := mul_nonneg (Nat.cast_nonneg _) (hw _)
  have hsum : (∑ i, totals w i) = 1 := by
    have hexpand (u : X → ℝ) : (∑ x, weight u x) = ∑ i, u i := by
      norm_num [weight, group, divisor, Fin.sum_univ_succ] <;> ring
    rw [← hexpand, hweight, hn]
  have h := sparse_of_cells cells (totals w) hnon hsum (by simpa only [hweight] using hind)
  simpa only [hweight] using h
end W9061605Reflection
'''
(out/'ReflectionDomain.lean').write_text(s)
ss=''.join('import ReflectionRoot%02d\n'%i for i in range(64))+'import ReflectionDomain\nset_option maxRecDepth 100000\nnamespace W9061605Reflection\ntheorem all_cells (k : Fin 64) : W9061605Half.Good (rootCell k) := by\n  fin_cases k\n'
for i in range(64):ss+='  · exact W9061605Half.ReflectionRoot%02d.sparse\n'%i
ss+='''theorem reflection_sparse_half (w : W9061605Half.V → ℝ) (hw : ∀ x, 0 ≤ w x) (hn : (∑ x, w x) = 1)
    (fixed : ∀ x y, group x = group y → w x = w y)
    (hind : ∀ s : W9061605Half.V → Bool, independent s → (∑ x, if s x then w x else 0) ≤ 2/5) :
    ∃ h : W9061605Half.V → ℝ, (∀ x, 0 ≤ h x ∧ h x ≤ w x) ∧ (∑ x, h x) = 1/2 ∧
      W160Interpolation.edge W9061605Half.rel h h ≤ 1/25 :=
  sparse_for_reflection_of_cells all_cells w hw hn fixed hind
end W9061605Reflection
#print axioms W9061605Reflection.reflection_sparse_half
''';ss=ss.replace('namespace W9061605Reflection\ntheorem all_cells','namespace W9061605Reflection\nopen scoped BigOperators\ntheorem all_cells');(out/'ReflectionConclusion.lean').write_text(ss)
