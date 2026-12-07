import QuadAnchors
import QuadOrientation
import OMAStatements.S_erdos_132

namespace Erdos132.QuadraticPalette.Local
open Finset Erdos132.PlanarGram Erdos132.QuadraticPalette.Orientation
set_option maxHeartbeats 2000000
set_option maxRecDepth 120000

def circulant {R : Type*} [CommRing R] (d t u v : R) :=
  (2*d)^3 + 2*(2*d-t)*(2*d-u)*(2*d-v) -
    (2*d)*((2*d-t)^2+(2*d-u)^2+(2*d-v)^2)

/-- A local necessary condition for three distinct same-distance neighbours.
Their three unit radial vectors in a plane have singular Gram matrix. -/
theorem three_spokes (o a b c : Plane) (d : ℝ)
    (ha : scaled o a=d) (hb : scaled o b=d) (hc : scaled o c=d) :
    circulant d (scaled a b) (scaled a c) (scaled b c)=0 := by
  have old := gram_eq_zero o a b c
  have h : gramPolynomial (scaled o a) (scaled o b) (scaled o c)
      (scaled a b) (scaled a c) (scaled b c)=0 := by
    unfold gramPolynomial at old ⊢
    unfold scaled
    linear_combination 8*old
  rw [ha,hb,hc] at h
  unfold gramPolynomial at h
  unfold circulant
  linear_combination h

def singular_forces_triangle (d : K) : Bool :=
  palette.all fun t => palette.all fun u => palette.all fun v =>
    decide (circulant d t u v≠0 ∨ t=d ∨ u=d ∨ v=d)

theorem low_local : singular_forces_triangle low=true := by decide
theorem high_local : singular_forces_triangle high=true := by decide

def frame (d : K) : Frame := ⟨d,d,d,false⟩

private def lowArrows : List (ℕ×ℕ) := [(7,37),(37,42),(42,7),(50,7),(80,37),(85,42)]
private def highArrows : List (ℕ×ℕ) := [(28,148),(88,168),(98,148),(148,168),(158,28),(168,28)]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem low_pins : verify (frame low) (frame low).pool (.leaf lowArrows)=true := by decide

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem high_pins : verify (frame high) (frame high).pool (.leaf highArrows)=true := by decide

theorem pins_budget {d : K} (arrows : List (ℕ×ℕ))
    (pass : verify (frame d) (frame d).pool (.leaf arrows)=true) : (frame d).Budget := by
  intro _ C inc cl
  obtain ⟨o,h⟩ := verified_orientation _ _ _ C pass inc cl
  exact oriented_card C _ (frame d).hit_symm o h

theorem low_budget : (frame low).Budget := pins_budget lowArrows low_pins

theorem high_budget : (frame high).Budget := pins_budget highArrows high_pins

private theorem pointwise_count (A : Finset Plane) (d : K)
    (bound : ∀x∈A, (A.filter (fun y => x≠y ∧ scaled x y=ev d)).card≤2) :
    (A.offDiag.filter (fun e => scaled e.1 e.2=ev d)).card≤2*A.card := by
  classical
  let E := A.offDiag.filter (fun e => scaled e.1 e.2=ev d)
  have singletonRow (x : Plane) (hx : x∈A) : (E.filter (fun e => e.1=x)).card≤2 := by
    refine le_trans ?_ (bound x hx)
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨p,q⟩ hp
      obtain ⟨he,rfl⟩ := mem_filter.mp hp
      obtain ⟨h,eq⟩ := mem_filter.mp he
      obtain ⟨_,hq,ne⟩ := mem_offDiag.mp h
      exact mem_filter.mpr ⟨hq,ne,eq⟩
    · rintro ⟨p,q⟩ h₁ ⟨s,t⟩ h₂ eq
      exact Prod.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) eq
  change E.card≤_
  calc E.card = ∑x∈A,(E.filter (fun e => e.1=x)).card :=
          card_eq_sum_card_fiberwise
            (fun e he => (mem_offDiag.mp (mem_filter.mp he).1).1)
       _ ≤ ∑_x∈A,2 := sum_le_sum singletonRow
       _ = 2*A.card := by simp [Nat.mul_comm]

/-- A high-degree star supplies an equilateral target triangle. All possible
profiles about that one triangle are certified by six arrows; the
triangle-free case is handled by summing the at-most-two neighbours. -/
theorem physical_ordered (A : Finset Plane) (values : HasPalette A) (d : K)
    (nonzero : ev d≠0) (local_test : singular_forces_triangle d=true)
    (budget : (frame d).Budget) :
    (A.offDiag.filter (fun e => scaled e.1 e.2=ev d)).card≤2*A.card := by
  classical
  by_cases tr : ∃o∈A, ∃a∈A, ∃b∈A,
      scaled o a=ev d ∧ scaled o b=ev d ∧ scaled a b=ev d
  · obtain ⟨o,ho,a,ha,b,hb,h₁,h₂,h₃⟩ := tr
    have nz : (frame d).den≠0 := by
      intro z
      have eq := congrArg ev z
      have zz : 3*(ev d)^2=0 := by
        simp [frame,Frame.den,Frame.det,Frame.cross] at eq
        linear_combination eq
      exact nonzero (by nlinarith)
    exact anchored A values o a b ho ha hb (frame d) h₁.symm h₂.symm h₃.symm
      (by simp [frame]) nz budget
  · apply pointwise_count A d
    intro o ho
    by_contra! many
    obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp many
    obtain ⟨Aa,_,ra⟩ := mem_filter.mp ha
    obtain ⟨Ab,_,rb⟩ := mem_filter.mp hb
    obtain ⟨Ac,_,rc⟩ := mem_filter.mp hc
    obtain ⟨t,ht,ta⟩ := values a Aa b Ab ab
    obtain ⟨u,hu,ua⟩ := values a Aa c Ac ac
    obtain ⟨v,hv,va⟩ := values b Ab c Ac bc
    have zero : circulant d t u v=0 := by
      apply ev_inj
      rw [map_zero]
      have h := three_spokes o a b c (ev d) ra rb rc
      rw [ta,ua,va] at h
      simpa [circulant] using h
    have yes := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp local_test t ht) u hu) v hv)
    rcases yes with bad|et|eu|ev'
    · exact bad zero
    · exact tr ⟨o,ho,a,Aa,b,Ab,ra,rb,et ▸ ta⟩
    · exact tr ⟨o,ho,a,Aa,c,Ac,ra,rc,eu ▸ ua⟩
    · exact tr ⟨o,ho,b,Ab,c,Ac,rb,rc,ev' ▸ va⟩

theorem frequency_of_local (A : Finset Plane) (values : HasPalette A) (d : K)
    (nz : ev d≠0) (test : singular_forces_triangle d=true) (cap : (frame d).Budget)
    (r : ℝ) (hr : 2*r^2=ev d) : OMA.S_erdos_132.pairMultiplicity A r ≤ A.card := by
  classical
  have sub : A.offDiag.filter (fun p => dist p.1 p.2=r) ⊆
      A.offDiag.filter (fun p => scaled p.1 p.2=ev d) := by
    intro p hp
    obtain ⟨mem,eq⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem,by simpa only [scaled,sqDist,eq] using hr⟩
  exact Nat.div_le_of_le_mul ((card_le_card sub).trans (physical_ordered A values d nz test cap))

theorem canonical (A : Finset Plane)
    (values : ∀ x∈A, ∀ y∈A, x≠y →
      2*(dist x y)^2∈([2-Real.sqrt 3,1,2,2+Real.sqrt 3,6] : List ℝ)) :
    OMA.S_erdos_132.pairMultiplicity A (Real.sqrt ((2-Real.sqrt 3)/2)) ≤ A.card ∧
    OMA.S_erdos_132.pairMultiplicity A (Real.sqrt ((2+Real.sqrt 3)/2)) ≤ A.card := by
  have pal : HasPalette A := by
    intro x hx y hy ne
    have h := values x hx y hy ne
    have mp : palette.map (fun t => ev t) =
        ([2-Real.sqrt 3,1,2,2+Real.sqrt 3,6]:List ℝ) := by simp [palette]
    rw [←mp] at h
    obtain ⟨d,hd,eq⟩ := List.mem_map.mp h
    exact ⟨d,hd,eq.symm⟩
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have hp : 0<2-Real.sqrt 3 := by nlinarith [sq_nonneg (Real.sqrt 3-2)]
  have hq : 0<2+Real.sqrt 3 := by positivity
  constructor
  · apply frequency_of_local A pal low (by simpa using hp.ne') low_local
      (pins_budget lowArrows low_pins)
    rw [Real.sq_sqrt (by positivity),ev_low]
    ring
  · apply frequency_of_local A pal high (by simpa using hq.ne') high_local
      (pins_budget highArrows high_pins)
    rw [Real.sq_sqrt (by positivity),ev_high]
    ring

#print axioms canonical

#print axioms three_spokes
#print axioms low_local
#print axioms high_local
#print axioms low_pins
#print axioms high_pins
#print axioms physical_ordered
end Erdos132.QuadraticPalette.Local
