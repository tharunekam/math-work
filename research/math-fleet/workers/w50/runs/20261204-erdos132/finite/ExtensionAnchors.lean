import PlanarGram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Erdos132.ExtensionAnchors

open Finset Erdos132.PlanarGram
open scoped Classical

noncomputable def det (a b c : Plane) : ℝ :=
  (b 0-a 0)*(c 1-a 1) - (b 1-a 1)*(c 0-a 0)

private noncomputable def rhs (a b : Plane) (r s : ℝ) : ℝ :=
  (r-s)+(b 0)^2+(b 1)^2-(a 0)^2-(a 1)^2

/-- Four times the squared oriented area in terms of squared edge lengths. -/
def heron (r s t : ℝ) : ℝ := 2*(r*s+r*t+s*t)-(r^2+s^2+t^2)

theorem heron_eq (a b c : Plane) :
    heron (sqDist a b) (sqDist a c) (sqDist b c) = 4*(det a b c)^2 := by
  simp only [heron,sqDist_coords,det]
  ring

theorem noncollinear_of_heron (a b c : Plane)
    (cert : heron (sqDist a b) (sqDist a c) (sqDist b c)≠0) : det a b c≠0 := by
  intro zero
  apply cert
  rw [heron_eq,zero]
  ring

/-- Two independent differences of squared distances specify a unique
point. Zero inputs compute the circumcenter of the three anchors. -/
noncomputable def reconstruct (a b c : Plane) (r s t : ℝ) : Plane :=
  !₂[(rhs a b r s*(c 1-a 1)-rhs a c r t*(b 1-a 1))/(2*det a b c),
     ((b 0-a 0)*rhs a c r t-(c 0-a 0)*rhs a b r s)/(2*det a b c)]

theorem reconstruct_actual (p a b c : Plane) (noncollinear : det a b c ≠ 0) :
    p = reconstruct a b c (sqDist p a) (sqDist p b) (sqDist p c) := by
  have nonzero : (2:ℝ)*det a b c ≠ 0 := mul_ne_zero two_ne_zero noncollinear
  ext i
  fin_cases i
  · change p 0 = _ / (2*det a b c)
    apply (eq_div_iff nonzero).mpr
    simp only [rhs,det,sqDist_coords]
    ring
  · change p 1 = _ / (2*det a b c)
    apply (eq_div_iff nonzero).mpr
    simp only [rhs,det,sqDist_coords]
    ring

theorem equal_radii (p a b c : Plane) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (h₁ : sqDist p a=sqDist p b) (h₂ : sqDist p a=sqDist p c) :
    det a b c≠0 := by
  intro vanish
  have radial (q : Plane) (eq : sqDist p a=sqDist p q) :
      sqDist a q=2*((p 0-a 0)*(q 0-a 0)+(p 1-a 1)*(q 1-a 1)) := by
    calc
      _ = 2*((p 0-a 0)*(q 0-a 0)+(p 1-a 1)*(q 1-a 1))+(sqDist p q-sqDist p a) := by
        simp only [sqDist_coords]; ring
      _ = _ := by rw [eq]; ring
  have horizontal : sqDist a b*(c 0-a 0)-sqDist a c*(b 0-a 0)=0 := by
    rw [radial b h₁,radial c h₂]
    calc
      _ = -2*(p 1-a 1)*det a b c := by rw [det]; ring
      _ = _ := by rw [vanish]; ring
  have vertical : sqDist a b*(c 1-a 1)-sqDist a c*(b 1-a 1)=0 := by
    rw [radial b h₁,radial c h₂]
    calc
      _ = 2*(p 0-a 0)*det a b c := by rw [det]; ring
      _ = _ := by rw [vanish]; ring
  have factor : sqDist a b*sqDist a c*sqDist b c =
      (sqDist a b*(c 0-a 0)-sqDist a c*(b 0-a 0))^2+
      (sqDist a b*(c 1-a 1)-sqDist a c*(b 1-a 1))^2 := by
    simp only [sqDist_coords]; ring
  have positive := mul_pos (mul_pos (sqDist_pos ab) (sqDist_pos ac)) (sqDist_pos bc)
  rw [factor,horizontal,vertical] at positive
  norm_num at positive

/-- Every compatible extension point is found by exactly the two finite
searches used by the published-pattern replay. The allowance is two for
an ordinary new colour, and may be one for a unique distinguished edge. -/
theorem select_radii (S : Finset Plane) (p : Plane) (old fresh : Finset ℝ) (allow : ℝ → ℕ)
    (selected : Plane → Plane → Plane → Prop)
    (labels : ∀ x ∈ S, sqDist p x ∈ old ∨ sqDist p x ∈ fresh)
    (allowance : ∀ t ∈ fresh, (S.filter (fun x => sqDist p x=t)).card≤2 →
      (S.filter (fun x => sqDist p x=t)).card≤allow t)
    (cover : ∀ T ⊆ S, S.card-(∑ t ∈ fresh, allow t)≤T.card →
      ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, det a b c≠0 ∧ selected a b c) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, det a b c≠0 ∧
      (sqDist p a=sqDist p b ∧ sqDist p a=sqDist p c ∨
       selected a b c ∧ sqDist p a ∈ old ∧ sqDist p b ∈ old ∧ sqDist p c ∈ old) := by
  classical
  by_cases many : ∃ t ∈ fresh, 2 < (S.filter (fun x => sqDist p x=t)).card
  · obtain ⟨t,_,large⟩ := many
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp large
    obtain ⟨ha,ea⟩ := mem_filter.mp ha
    obtain ⟨hb,eb⟩ := mem_filter.mp hb
    obtain ⟨hc,ec⟩ := mem_filter.mp hc
    have noncol := equal_radii p a b c ab ac bc (ea.trans eb.symm) (ea.trans ec.symm)
    exact ⟨a,ha,b,hb,c,hc,noncol,Or.inl ⟨ea.trans eb.symm,ea.trans ec.symm⟩⟩
  · let T := S.filter fun x => sqDist p x ∈ old
    have sub : T⊆S := filter_subset _ _
    have freshOnly (x : Plane) (hx : x∈S \ T) : sqDist p x∈fresh := by
      obtain ⟨site,newer⟩ := mem_sdiff.mp hx
      exact (labels x site).resolve_left (fun h => newer (mem_filter.mpr ⟨site,h⟩))
    have room : (S \ T).card ≤ ∑ t ∈ fresh, allow t := calc
      _ = ∑ t ∈ fresh, ((S \ T).filter fun x => sqDist p x=t).card :=
        card_eq_sum_card_fiberwise (f := sqDist p) freshOnly
      _ ≤ _ := by
        apply sum_le_sum
        intro t ht
        apply le_trans _ (allowance t ht (Nat.le_of_not_gt (fun h => many ⟨t,ht,h⟩)))
        apply card_le_card
        intro x hx
        obtain ⟨h,e⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨(mem_sdiff.mp h).1,e⟩
    have partition := card_sdiff_add_card_eq_card sub
    obtain ⟨a,ha,b,hb,c,hc,noncol,chosen⟩ := cover T sub (by omega)
    exact ⟨a,sub ha,b,sub hb,c,sub hc,noncol,Or.inr
      ⟨chosen,(mem_filter.mp ha).2,(mem_filter.mp hb).2,(mem_filter.mp hc).2⟩⟩

theorem enumerate_selected (S : Finset Plane) (p : Plane) (old fresh : Finset ℝ) (allow : ℝ → ℕ)
    (selected : Plane → Plane → Plane → Prop)
    (labels : ∀ x ∈ S, sqDist p x ∈ old ∨ sqDist p x ∈ fresh)
    (allowance : ∀ t ∈ fresh, (S.filter (fun x => sqDist p x=t)).card≤2 →
      (S.filter (fun x => sqDist p x=t)).card≤allow t)
    (cover : ∀ T ⊆ S, S.card-(∑ t ∈ fresh, allow t)≤T.card →
      ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, det a b c≠0 ∧ selected a b c) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, det a b c≠0 ∧
      (p=reconstruct a b c 0 0 0 ∨
       selected a b c ∧ ∃ r ∈ old, ∃ s ∈ old, ∃ t ∈ old, p=reconstruct a b c r s t) := by
  obtain ⟨a,ha,b,hb,c,hc,noncol,kind⟩ := select_radii S p old fresh allow selected labels allowance cover
  refine ⟨a,ha,b,hb,c,hc,noncol,?_⟩
  have actual := reconstruct_actual p a b c noncol
  rcases kind with ⟨ab,ac⟩ | ⟨chosen,ra,rb,rc⟩
  · left
    rw [← ab,← ac] at actual
    simpa [reconstruct,rhs] using actual
  · exact Or.inr ⟨chosen,_,ra,_,rb,_,rc,actual⟩

theorem enumerate (S : Finset Plane) (p : Plane) (old fresh : Finset ℝ) (allow : ℝ → ℕ)
    (labels : ∀ x ∈ S, sqDist p x ∈ old ∨ sqDist p x ∈ fresh)
    (allowance : ∀ t ∈ fresh, (S.filter (fun x => sqDist p x=t)).card≤2 →
      (S.filter (fun x => sqDist p x=t)).card≤allow t)
    (cover : ∀ T ⊆ S, S.card-(∑ t ∈ fresh, allow t)≤T.card →
      ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, det a b c≠0) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, det a b c≠0 ∧
      (p=reconstruct a b c 0 0 0 ∨
       ∃ r ∈ old, ∃ s ∈ old, ∃ t ∈ old, p=reconstruct a b c r s t) := by
  have supply (T : Finset Plane) (sub : T⊆S) (large : S.card-(∑ t ∈ fresh, allow t)≤T.card) :
      ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, det a b c≠0 ∧ True := by
    obtain ⟨a,ha,b,hb,c,hc,hn⟩ := cover T sub large
    exact ⟨a,ha,b,hb,c,hc,hn,trivial⟩
  obtain ⟨a,ha,b,hb,c,hc,hn,alternatives⟩ :=
    enumerate_selected S p old fresh allow (fun _ _ _ => True) labels allowance supply
  exact ⟨a,ha,b,hb,c,hc,hn,alternatives.imp id And.right⟩

end Erdos132.ExtensionAnchors
#print axioms Erdos132.ExtensionAnchors.heron_eq
#print axioms Erdos132.ExtensionAnchors.reconstruct_actual
#print axioms Erdos132.ExtensionAnchors.equal_radii
#print axioms Erdos132.ExtensionAnchors.select_radii
#print axioms Erdos132.ExtensionAnchors.enumerate_selected
#print axioms Erdos132.ExtensionAnchors.enumerate
