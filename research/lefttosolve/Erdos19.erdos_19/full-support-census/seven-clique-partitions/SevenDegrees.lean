import SevenPrivateSites
import SevenGeometry
import SevenObserved

namespace E19Seven

theorem private_degree (core low : List Nat) (i : Nat) (small : i<6) :
    degreeAt (baseSites core (multiplicities low)) i =
      degreeAt core i + low.count (2^i) := by
  rw [private_buckets]
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases cases with h|h|h|h|h|h <;> subst i <;>
    simp +decide [degreeAt,singles,List.flatMap_cons,List.countP_replicate]

theorem observed_degree (points : List Nat) (inc : Nat → Nat → Bool) (i : Nat) (small : i<6) :
    degreeAt (occupiedBase points (signature inc)) i = points.countP (inc i) := by
  induction points with
  | nil => simp [occupiedBase,degreeAt]
  | cons p ps ih =>
    have eq := signature_bit inc p i small
    by_cases z : signature inc p=0
    · have zero : inc i p=false := by rw [←eq,z]; simp
      simpa [occupiedBase,degreeAt,List.countP_cons,z,zero] using ih
    · cases bit : inc i p <;>
        simp [occupiedBase,degreeAt,z,eq,bit] at ih ⊢ <;> omega

/-- The six measured line sizes determine the admissibility of the private
buckets. Each base point contributes exactly the corresponding bit. -/
theorem fits_from_geometry (core low points : List Nat) (inc : Nat → Nat → Bool)
    (base : (baseSites core (multiplicities low)).Perm (occupiedBase points (signature inc)))
    (bounds : ∀ i : Fin 6,3≤points.countP (inc i.val) ∧ points.countP (inc i.val)≤5) :
    Fits (degrees core) (multiplicities low) := by
  have bound (i : Nat) (hi : i<6) :
      3≤degreeAt core i+low.count (2^i) ∧ degreeAt core i+low.count (2^i)≤5 := by
    rw [←private_degree core low i hi]
    have eq : degreeAt (baseSites core (multiplicities low)) i =
        degreeAt (occupiedBase points (signature inc)) i := base.countP_eq _
    rw [eq,observed_degree points inc i hi]
    exact bounds ⟨i,hi⟩
  exact Fits.cons (bound 0 (by decide)).1 (bound 0 (by decide)).2
    (Fits.cons (bound 1 (by decide)).1 (bound 1 (by decide)).2
    (Fits.cons (bound 2 (by decide)).1 (bound 2 (by decide)).2
    (Fits.cons (bound 3 (by decide)).1 (bound 3 (by decide)).2
    (Fits.cons (bound 4 (by decide)).1 (bound 4 (by decide)).2
    (Fits.cons (bound 5 (by decide)).1 (bound 5 (by decide)).2 Fits.nil)))))

end E19Seven
#print axioms E19Seven.fits_from_geometry
