import FaceSupport
import FaceMass
import Mathlib.Tactic.Positivity

open VegaFaceMass

namespace VegaFaceMasks
noncomputable section

def profiles (c d : Nat) : Set Profile :=
  {p | ∃ m∈independentMasks, profile c d m=p}

private theorem upper_profiles {c d : Nat} (hc : c∈cycleMasks) (hd : d∈cycleMasks) :
    ∀ p∈profiles c d, p.1≤5 ∧ p.2.1≤2 ∧ p.2.2≤2 := by
  rintro _ ⟨m,hm,rfl⟩
  exact ⟨(coordinate_bounds hc hm).1,(coordinate_bounds hc hm).2,(coordinate_bounds hd hm).2⟩

private theorem no_full {c d : Nat} (hc : c∈cycleMasks) (hd : d∈cycleMasks)
    (ex : exceptionalPair c d=true) :
    ∀ p∈profiles c d, p.1≤4 ∨ p.2.1≤1 ∨ p.2.2≤1 := by
  rintro _ ⟨m,hm,rfl⟩
  change size m≤4 ∨ overlap m c≤1 ∨ overlap m d≤1
  obtain ⟨b1,b2⟩ := coordinate_bounds hc hm
  have b3 := (coordinate_bounds hd hm).2
  by_cases p1 : size m≤4
  · exact Or.inl p1
  by_cases p2 : overlap m c≤1
  · exact Or.inr (Or.inl p2)
  by_cases p3 : overlap m d≤1
  · exact Or.inr (Or.inr p3)
  have m1 : size m=5 := by omega
  have m2 : overlap m c=2 := by omega
  have m3 : overlap m d=2 := by omega
  have no := (shared_iff hc hd).mp ⟨m,(maximizing_iff hc hm).mpr ⟨m1,m2⟩,
                                         (maximizing_iff hd hm).mpr ⟨m1,m3⟩⟩
  simp [ex] at no

private theorem all_small : independentMasks.all (fun m => Nat.ble m 8191)=true := rfl

private theorem independent_small {m : Nat} (hm : m∈independentMasks) : m<8192 :=
  Nat.lt_succ_of_le (Nat.le_of_ble_eq_true (List.all_eq_true.mp all_small m hm))

/-- For coefficients x,y,z this is exactly the mass of an independent vertex mask:
x per vertex, y on every vertex of the first cycle, z on every vertex of the second. -/
def originalScores (c d : Nat) (x y z : ℝ) : Set ℝ :=
  {h | ∃ m : Nat, m<8192 ∧ independent m=true ∧ value x y z (profile c d m)=h}

private theorem original_scores_eq (c d : Nat) (x y z : ℝ) :
    originalScores c d x y z = value x y z '' profiles c d := by
  ext h
  constructor
  · rintro ⟨m,small,ind,eq⟩
    exact ⟨profile c d m,⟨m,(independent_iff _ small).mp ind,rfl⟩,eq⟩
  · rintro ⟨_,⟨m,hm,rfl⟩,eq⟩
    have small := independent_small hm
    exact ⟨m,small,(independent_iff _ small).mpr hm,eq⟩

/-- Exact weighted independence for every pair of induced pentagons in the
registered graph, including all boundary ties and coincident cycles. -/
theorem every_original_face (c d : Nat) (cs : c<8192) (ds : d<8192)
    (cp : pentagon c=true) (dp : pentagon d=true)
    (u a b : ℝ) (hu : 0≤u) (ha : 0≤a) (hb : 0≤b) :
    IsGreatest (originalScores c d (u/13) (a/5) (b/5))
      (if exceptionalPair c d then
        ceiling (u/13) (a/5) (b/5) - min (u/13) (min (a/5) (b/5))
       else ceiling (u/13) (a/5) (b/5)) := by
  have hc := (pentagon_iff _ cs).mp cp
  have hd := (pentagon_iff _ ds).mp dp
  have hx : 0≤u/13 := by positivity
  have hy : 0≤a/5 := by positivity
  have hz : 0≤b/5 := by positivity
  rw [original_scores_eq]
  cases ex : exceptionalPair c d with
  | false =>
    obtain ⟨m,mc,md⟩ := (shared_iff hc hd).mpr ex
    have hm := maximizer_independent hc mc
    obtain ⟨n1,n2⟩ := (maximizing_iff hc hm).mp mc
    have n3 := ((maximizing_iff hd hm).mp md).2
    exact ordinary _ _ _ hx hy hz (upper_profiles hc hd)
      ⟨m,hm,by simp only [profile,n1,n2,n3]⟩
  | true =>
    obtain ⟨w1,w2,w3⟩ := exceptional_witnesses hc hd ex
    exact exceptional _ _ _ hx hy hz (upper_profiles hc hd) (no_full hc hd ex) w1 w2 w3

end
end VegaFaceMasks
#print axioms VegaFaceMasks.every_original_face
