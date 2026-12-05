module
prelude
public import RationalGapEstimate

@[expose] public section
namespace Erdos41.RationalGapWalk

/-- Signs are arbitrary; each nonzero partial sum is an integer multiple
of p^(D-e) in the common denominator at the current exponent gap e. -/
inductive Walk (p q D : Nat) : Nat → Nat → Int → Int → Prop where
  | stop (k d : Nat) (s : Int) : Walk p q D k d s s
  | next {k d e : Nat} {s z v : Int} (order : d≤e) (top : e≤D)
      (size : z.natAbs=mass p q D e) (lattice : p^(D-e)≤(s+z).natAbs)
      (tail : Walk p q D k e (s+z) v) : Walk p q D (k+1) d s v

theorem deviation {p q D k d : Nat} {s v : Int} (pq : q≤p) (h : Walk p q D k d s v) :
    (v-s).natAbs≤ k*mass p q D d := by
  induction h with
  | stop k d s => simp
  | @next k d e s z v de eD size lattice tail ih =>
    have eq : v-s=(v-(s+z))+z := by omega
    calc
      _ ≤ (v-(s+z)).natAbs+z.natAbs := eq ▸ Int.natAbs_add_le _ _
      _ ≤ k*mass p q D e+mass p q D e := by rw [size]; exact Nat.add_le_add_right ih _
      _ = (k+1)*mass p q D e := (Nat.succ_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (mass_mono p q D d e pq de eD)

theorem separated {p q D K k d : Nat} {s v : Int} (hq : 0<q) (hp : q<p)
    (h : Walk p q D k d s v) (limit : k≤K) (base : d≤D) (lattice : p^(D-d)≤s.natAbs) :
    p^D≤2*p^(cap p q K k d)*v.natAbs := by
  have positive:=Nat.lt_trans hq hp
  induction h with
  | stop k d s =>
    have restore : D=d+(D-d) := (Nat.add_sub_of_le base).symm
    have prod : p^D=p^d*p^(D-d) := (congrArg (fun n => p^n) restore).trans (Nat.pow_add ..)
    have mono : p^d≤p^(cap p q K k d) := Nat.pow_le_pow_right positive (cap_ge p q K _ _ positive hq)
    rw [prod]; apply Nat.mul_le_mul _ lattice; omega
  | @next k d e s z v de eD size nonzero tail ih =>
    by_cases close : e≤(p*q)*d+(2*K)*q
    · have next := ih (by omega) eD nonzero
      exact Nat.le_trans next (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right positive (cap_mono p q K k e _ close))))
    · have gap := far p q K d e hq hp (by omega)
      have drop : D-d=(e-d)+(D-e) := by omega
      have pow : p^(D-d)=p^(e-d)*p^(D-e) := (congrArg (fun n => p^n) drop).trans (Nat.pow_add ..)
      have scale : (2*K)*mass p q D e≤p^(D-d) := by
        rw [pow,mass,←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ gap
      have diam := Nat.le_trans (deviation (Nat.le_of_lt hp) (Walk.next (Nat.le_refl e) eD size nonzero tail))
        (Nat.mul_le_mul_right (mass p q D e) limit)
      have eq : s=v+(-(v-s)) := by omega
      have triangle : s.natAbs≤v.natAbs+(v-s).natAbs := by
        calc
          _ = (v+(-(v-s))).natAbs := congrArg Int.natAbs eq
          _ ≤ v.natAbs+(-(v-s)).natAbs := Int.natAbs_add_le _ _
          _ = _ := by rw [Int.natAbs_neg]
      rw [Nat.mul_assoc] at scale
      have half : p^(D-d)≤2*v.natAbs := by omega
      have restore : D=d+(D-d) := (Nat.add_sub_of_le base).symm
      have mono : p^d≤p^(cap p q K (k+1) d) := Nat.pow_le_pow_right positive (cap_ge p q K _ _ positive hq)
      calc
        p^D = p^d*p^(D-d) := (congrArg (fun n => p^n) restore).trans (Nat.pow_add ..)
        _ ≤ p^(cap p q K (k+1) d)*(2*v.natAbs) := Nat.mul_le_mul mono half
        _ = _ := by ac_rfl

end Erdos41.RationalGapWalk
#print axioms Erdos41.RationalGapWalk.separated
