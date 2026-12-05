module

prelude
public import Init

@[expose] public section
namespace Erdos41.AncestralCap

/-- Equality of h-term sums modulo m determines the multiset of representatives. -/
def ModularBh (P : Nat → Prop) (m h : Nat) : Prop :=
  ∀ u v : List Nat, (∀ x ∈ u, P x) → (∀ x ∈ v, P x) →
    u.length=h → v.length=h → u.sum%m=v.sum%m → u.Perm v

/-- Three distinct representatives of a modular B_h set cannot lie in an interval
of diameter at most h. Here r,d are the two successive positive gaps. -/
theorem triple_span {P : Nat → Prop} {a r d m h : Nat} (hr : 0<r) (hd : 0<d)
    (ha : P a) (hb : P (a+r)) (hc : P (a+r+d)) (H : ModularBh P m h) :
    h < r+d := by
  apply Classical.byContradiction
  intro bad
  have le : r+d ≤ h := by omega
  let n := h-(r+d)
  let u := List.replicate (n+d) a ++ List.replicate r (a+r+d)
  let v := List.replicate n a ++ List.replicate (r+d) (a+r)
  have su : ∀ x ∈ u, P x := by
    intro x hx
    simp only [u, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact ha
    · exact hc
  have sv : ∀ x ∈ v, P x := by
    intro x hx
    simp only [v, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact ha
    · exact hb
  have lu : u.length=h := by
    simp only [u, List.length_append, List.length_replicate, n]
    omega
  have lv : v.length=h := by
    simp only [v, List.length_append, List.length_replicate, n]
    omega
  have se : u.sum=v.sum := by
    simp [u, v, List.sum_append, List.sum_replicate_nat, Nat.mul_add,
      Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  have perm := H u v su sv lu lv (congrArg (fun y : Nat => y%m) se)
  have inside : a+r+d ∈ u :=
    List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega,rfl⟩)
  have outside := perm.mem_iff.mp inside
  simp only [v, List.mem_append, List.mem_replicate] at outside
  rcases outside with ⟨_,h₁⟩ | ⟨_,h₂⟩ <;> omega

end Erdos41.AncestralCap
#print axioms Erdos41.AncestralCap.triple_span
