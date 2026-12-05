import WeightedCapSections

namespace W102.HostMoments

open WeightedCapSections

/-- A weighted version of the host/direction incidence transpose. -/
theorem weighted_incidence_balance {H : Type u} {P : Type v}
    (hosts : List H) (points : List P) (inc : H → P → Bool)
    (multiplicityWeight value : P → Nat)
    (cols : ∀ p, p ∈ points →
      total hosts (fun h => mark (inc h p)) = 1 + 3 * multiplicityWeight p) :
    total hosts (fun h => total points (fun p => value p * mark (inc h p))) =
      total points value + 3 * total points (fun p => value p * multiplicityWeight p) := by
  calc
    _ = total points (fun p => total hosts (fun h => value p * mark (inc h p))) :=
      transpose hosts points _
    _ = total points (fun p => value p + 3 * (value p * multiplicityWeight p)) := by
      apply total_congr
      intro p hp
      rw [total_scale, cols p hp, Nat.mul_add, Nat.mul_one,
        Nat.mul_left_comm (value p) 3 (multiplicityWeight p)]
    _ = _ := by rw [total_add, total_scale]

theorem weighted_incidence_mod_three {H : Type u} {P : Type v}
    (hosts : List H) (points : List P) (inc : H → P → Bool)
    (multiplicityWeight value : P → Nat)
    (cols : ∀ p, p ∈ points →
      total hosts (fun h => mark (inc h p)) = 1 + 3 * multiplicityWeight p) :
    total hosts (fun h => total points (fun p => value p * mark (inc h p))) % 3 =
      total points value % 3 := by
  rw [weighted_incidence_balance hosts points inc multiplicityWeight value cols]
  omega

private theorem split_results {H : Type u} (hosts : List H) (meets : H → Bool) :
    total hosts (fun h => mark (meets h)) + total hosts (fun h => mark (!(meets h))) =
      hosts.length := by
  induction hosts with
  | nil => rfl
  | cons a xs ih =>
    have hm : mark (meets a) + mark (!(meets a)) = 1 := by
      cases meets a <;> rfl
    change (mark (meets a) + total xs (fun h => mark (meets h))) +
      (mark (!(meets a)) + total xs (fun h => mark (!(meets h)))) = xs.length + 1
    omega

/-- In a four-dimensional vector section the inclusive row flags correspond
    to projective intersection sizes 0, 1, 4, and 13. -/
theorem four_space_balance {H : Type u} {P : Type v}
    (hosts : List H) (points : List P) (inc : H → P → Bool)
    (weight : P → Nat) (meets containsLine containsPlane : H → Bool)
    (nh : hosts.length = 109) (np : points.length = 40)
    (cols : ∀ p, p ∈ points → total hosts (fun h => mark (inc h p)) = 1 + 3 * weight p)
    (rows : ∀ h, h ∈ hosts → total points (fun p => mark (inc h p)) =
      mark (meets h) + (3 * mark (containsLine h) + 9 * mark (containsPlane h))) :
    total hosts (fun h => mark (!(meets h))) + 3 * total points weight =
      69 + 3 * total hosts (fun h => mark (containsLine h)) +
        9 * total hosts (fun h => mark (containsPlane h)) := by
  have raw := section_balance hosts points inc weight 0
    (fun h => mark (meets h) + (3 * mark (containsLine h) + 9 * mark (containsPlane h)))
    cols (fun h hh => by simpa only [Nat.zero_add] using rows h hh)
  simp only [np, Nat.mul_zero, Nat.zero_add, total_add, total_scale] at raw
  have parts := split_results hosts meets
  rw [nh] at parts
  omega

theorem complementary_hosts_mod_three {H : Type u} {P : Type v}
    (hosts : List H) (points : List P) (inc : H → P → Bool)
    (weight : P → Nat) (meets containsLine containsPlane : H → Bool)
    (nh : hosts.length = 109) (np : points.length = 40)
    (cols : ∀ p, p ∈ points → total hosts (fun h => mark (inc h p)) = 1 + 3 * weight p)
    (rows : ∀ h, h ∈ hosts → total points (fun p => mark (inc h p)) =
      mark (meets h) + (3 * mark (containsLine h) + 9 * mark (containsPlane h))) :
    total hosts (fun h => mark (!(meets h))) % 3 = 0 := by
  have balance := four_space_balance hosts points inc weight meets containsLine containsPlane
    nh np cols rows
  omega

end W102.HostMoments
