prelude
import Init.Data.List.Pairwise
import Init.Omega
import Init.Data.Nat.Bitwise.Lemmas

namespace Support26407ForestAnchors

/-- Bit i says the i-th known anchor divides this leaf's successor. -/
def mask : List Nat → Nat → Nat
  | [], _ => 0
  | q :: qs, p => 2 * mask qs p + (if q ∣ p+1 then 1 else 0)

private theorem bounded (anchors : List Nat) (p : Nat) : mask anchors p < 2^anchors.length := by
  induction anchors with
  | nil => exact Nat.zero_lt_one
  | cons q qs ih =>
    simp only [mask, List.length_cons, Nat.pow_succ]
    split <;> omega

/-- An empty physical mask means no anchor divides the leaf successor. -/
theorem zero_iff (anchors : List Nat) (p : Nat) :
    mask anchors p = 0 ↔ ∀ q ∈ anchors, ¬ q ∣ p+1 := by
  induction anchors with
  | nil => simp [mask]
  | cons q qs ih =>
    change (2 * mask qs p + (if q ∣ p+1 then 1 else 0) = 0) ↔ _
    by_cases h : q ∣ p+1 <;> simp [h, Nat.mul_eq_zero, ih]

theorem contained (anchors : List Nat) (p : Nat) : mask anchors p &&& (2^anchors.length-1) = mask anchors p :=
  Nat.and_two_pow_sub_one_of_lt_two_pow (bounded anchors p)

theorem disjoint (anchors : List Nat) {p r : Nat}
    (separate : ∀ q ∈ anchors, ¬ (q ∣ p+1 ∧ q ∣ r+1)) : mask anchors p &&& mask anchors r = 0 := by
  induction anchors with
  | nil => simp [mask]
  | cons q qs ih =>
    have tails := ih (fun t ht => separate t (List.mem_cons_of_mem _ ht))
    have first := separate q (List.mem_cons_self ..)
    let a := mask (q::qs) p
    let b := mask (q::qs) r
    have ap : a = 2*mask qs p + (if q ∣ p+1 then 1 else 0) := by simp [a,mask]
    have bp : b = 2*mask qs r + (if q ∣ r+1 then 1 else 0) := by simp [b,mask]
    have ar : a/2 = mask qs p := by rw [ap]; split <;> omega
    have br : b/2 = mask qs r := by rw [bp]; split <;> omega
    have hi : (a &&& b)/2 = 0 := by rw [Nat.and_div_two,ar,br,tails]
    have lo : (a &&& b)%2 ≠ 1 := by
      intro h
      obtain ⟨ha,hb⟩ := (Nat.and_mod_two_eq_one.mp h)
      rw [ap] at ha
      rw [bp] at hb
      apply first
      constructor
      · split at ha <;> omega
      · split at hb <;> omega
    change a &&& b = 0
    omega

/-- Ordinary supplier uniqueness makes these actual anchor masks disjoint
at distinct leaves. Identical empty masks remain harmless. -/
theorem leaves_pairwise (anchors leaves : List Nat) (nd : leaves.Nodup)
    (unique : ∀ q ∈ anchors, ∀ p ∈ leaves, ∀ r ∈ leaves, q ∣ p+1 → q ∣ r+1 → p=r) :
    (leaves.map (mask anchors)).Pairwise (fun a b => a &&& b = 0) := by
  induction leaves with
  | nil => exact .nil
  | cons p ps ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    apply List.pairwise_cons.mpr
    constructor
    · intro m hm
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      apply disjoint
      intro q hq h
      have eq := unique q hq p (List.mem_cons_self ..) r (List.mem_cons_of_mem _ hr) h.1 h.2
      exact fresh (eq ▸ hr)
    · exact ih tail (fun q hq a ha b hb => unique q hq a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

#print axioms zero_iff
#print axioms contained
#print axioms disjoint
#print axioms leaves_pairwise
end Support26407ForestAnchors
