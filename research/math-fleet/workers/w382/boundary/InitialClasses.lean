import IntervalPartition
import PrefixCatalogue

namespace Erdos142Interval90.Boundary.InitialClasses
open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema

def Domain (depth initialWord : Nat) : Prop := ∀ s : Nat → Bool, Free s 90 →
  mask s 0 depth = initialWord → count s 0 45 = 21 → count s 0 90 ≤ 40

def Certified (classes : List (Nat × Nat)) : Prop := ∀ k ∈ classes, Domain k.1 k.2

theorem combine {xs ys : List (Nat × Nat)} (l : Certified xs) (r : Certified ys) :
    Certified (xs++ys) := by
  intro k member
  rcases List.mem_append.mp member with left | right
  · exact l k left
  · exact r k right

theorem one {d k : Nat} (domain : Domain d k) : Certified [(d,k)] := by
  intro row member
  have same : row = (d,k) := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using member
  subst row
  exact domain

theorem apply_checked {classes : List (Nat × Nat)} {s : Nat → Bool} (family : Certified classes)
    (free : Free s 90) (density : count s 0 45 = 21)
    (hit : classes.any (fun entry => decide (mask s 0 entry.1 = entry.2)) = true) :
    count s 0 90 ≤ 40 := by
  obtain ⟨p,listed,eq⟩ := List.any_eq_true.mp hit
  exact family p listed s free (of_decide_eq_true eq) density

theorem first_free {s : Nat → Bool} (free : Free s 90) : Free s 45 := by
  intro a d positive fits h0 h1 h2 h3
  exact free a d positive (by omega) h0 h1 h2 h3

theorem partition_case {s : Nat → Bool} {cs : List Nat} {w : Nat} (known : CapsValid cs)
    (free : Free s 90) (density : count s 0 45 = 21) (origin : mask s 0 45 = w)
    (parts : List Nat) (fits : parts.sum = 45)
    (cheap : budget (bound cs) (possible w) 0 parts ≤ 19) : count s 0 90 ≤ 40 := by
  have actual := partition_total known free parts fits
  rw [origin,density] at actual
  omega

end Erdos142Interval90.Boundary.InitialClasses
