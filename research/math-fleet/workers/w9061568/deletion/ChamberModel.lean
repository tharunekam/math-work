import ChamberFrontier
import UpstreamMelchiorR22H1

/-! The signed homogeneous covectors of the actual affine line arrangement.
The normalization is valid for each chamber of the finite H1 model. -/
namespace OMA.P_Erdos101_erdos_101_R22_H1.ChamberModel

open OMA.P_Erdos101_erdos_101_R22_H1
open FourPointLines.ChamberEnvelope
open scoped Classical
noncomputable section

abbrev HomPoint := ℝ × ℝ × ℝ

def liftPoint (x : ℝ × ℝ) : HomPoint := (x.1, x.2, 1)

def form (l : Line) : HomPoint →ₗ[ℝ] ℝ where
  toFun z := l.1 * z.1 + l.2.1 * z.2.1 + l.2.2 * z.2.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' t x := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring

def signed (A C : Finset Line) (l : ↥A) : HomPoint →ₗ[ℝ] ℝ :=
  sgnC C l.val • form l.val

theorem signed_lift (A C : Finset Line) (l : ↥A) (x : ℝ × ℝ) :
    signed A C l (liftPoint x) = sgnC C l.val * evalL l.val x := by
  simp [signed, liftPoint, form, evalL]

theorem reg_iff_positive (A C : Finset Line) (x : ℝ × ℝ) :
    inReg A C x ↔ ∀ l : ↥A, 0 < signed A C l (liftPoint x) := by
  constructor
  · intro h l
    rw [signed_lift]
    exact h l.val l.property
  · intro h l hl
    simpa only [signed_lift] using h ⟨l, hl⟩

theorem signed_separates {A C : Finset Line}
    (pair : ∃ p ∈ A, ∃ q ∈ A, crossL p q ≠ 0)
    (essential : ∀ x, ∃ l ∈ A, evalL l x ≠ 0) (z : HomPoint)
    (hz : ∀ l : ↥A, signed A C l z = 0) : z = 0 := by
  obtain ⟨x,y,w⟩ := z
  have van (l : Line) (hl : l ∈ A) :
      l.1*x + l.2.1*y + l.2.2*w = 0 := by
    have eq := hz ⟨l, hl⟩
    change sgnC C l * (l.1*x + l.2.1*y + l.2.2*w) = 0 at eq
    have hs : sgnC C l ≠ 0 := by by_cases h : l ∈ C <;> simp [sgnC,h]
    exact (mul_eq_zero.mp eq).resolve_left hs
  by_cases hw : w = 0
  · subst w
    obtain ⟨p, hp, q, hq, hpq⟩ := pair
    have hp' := van p hp
    have hq' := van q hq
    have hx : crossL p q * x = 0 := by
      unfold crossL
      linear_combination q.2.1 * hp' - p.2.1 * hq'
    have hy : crossL p q * y = 0 := by
      unfold crossL
      linear_combination p.1 * hq' - q.1 * hp'
    rw [(mul_eq_zero.mp hx).resolve_left hpq, (mul_eq_zero.mp hy).resolve_left hpq]
    rfl
  · obtain ⟨l, hl, hbad⟩ := essential (x/w,y/w)
    exfalso
    apply hbad
    change l.1*(x/w) + l.2.1*(y/w) + l.2.2 = 0
    field_simp [hw]
    linear_combination van l hl

theorem essential_of_four_cap {A : Finset Line} (hn : 5 ≤ A.card)
    (cap : ∀ x, mult A x ≤ 4) (x : ℝ × ℝ) : ∃ l ∈ A, evalL l x ≠ 0 := by
  classical
  by_contra! hz
  have hh : mult A x = A.card := by
    unfold mult
    rw [Finset.filter_true_of_mem hz]
  have hc := cap x
  omega

theorem nonparallel_pair {A : Finset Line} (hn : 5 ≤ A.card)
    (hnp : ∀ l ∈ A, ∀ k ∈ A, l ≠ k → crossL l k ≠ 0) :
    ∃ p ∈ A, ∃ q ∈ A, crossL p q ≠ 0 := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (show 1 < A.card by omega)
  exact ⟨p,hp,q,hq,hnp p hp q hq hpq⟩

def actualFrontier {A C : Finset Line} [Nonempty ↥A] (o : ℝ × ℝ) (ho : inReg A C o)
    (hn : 5 ≤ A.card) (cap : ∀ x, mult A x ≤ 4)
    (hnp : ∀ l ∈ A, ∀ k ∈ A, l ≠ k → crossL l k ≠ 0) :
    Direction (signed A C) ≃ₜ ↥(frontier (openSection (signed A C) (liftPoint o))) :=
  sphereFrontierHomeomorph (signed A C) (liftPoint o) ((reg_iff_positive A C o).mp ho)
    (signed_separates (nonparallel_pair hn hnp) (essential_of_four_cap hn cap))

theorem every_chamber_frontier {A C : Finset Line} (hc : C ∈ chambers A)
    (hn : 5 ≤ A.card) (cap : ∀ x, mult A x ≤ 4)
    (hnp : ∀ l ∈ A, ∀ k ∈ A, l ≠ k → crossL l k ≠ 0) :
    ∃ o, inReg A C o ∧ Nonempty
      (Direction (signed A C) ≃ₜ ↥(frontier (openSection (signed A C) (liftPoint o)))) := by
  obtain ⟨p, hp, q, hq, _⟩ := nonparallel_pair hn hnp
  let _ : Nonempty ↥A := ⟨⟨p,hp⟩⟩
  obtain ⟨o, ho⟩ := (Finset.mem_filter.mp hc).2
  exact ⟨o, ho, ⟨actualFrontier o ho hn cap hnp⟩⟩

end
end OMA.P_Erdos101_erdos_101_R22_H1.ChamberModel
