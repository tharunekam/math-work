prelude
import GreedyProfile
import Init.Data.List.Perm
import Init.Data.List.Nat.Range

namespace DenseSidon.Greedy

noncomputable def members (N : Nat) : List Nat :=
  (List.range (N+1)).filter (fun x => @decide (union x) (Classical.propDecidable _))

theorem member_iff {N x : Nat} : x ∈ members N ↔ x ≤ N ∧ union x := by
  simp [members, Nat.lt_succ_iff]

theorem members_nodup (N : Nat) : (members N).Nodup :=
  List.nodup_range.filter _

private theorem flat_length {α β : Type} (f : α → List β) (size : Nat)
    (h : ∀ a, (f a).length = size) (l : List α) :
    (l.flatMap f).length = l.length * size := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul]
    omega

private def values (S : List Nat) : List Nat :=
  S.flatMap fun a => S.flatMap fun b => S.map fun c => b+c-a-1

private theorem count_values (S : List Nat) : (values S).length = S.length^3 := by
  have inner (a b : Nat) : (S.map fun c => b+c-a-1).length = S.length := List.length_map _
  have mid (a : Nat) : (S.flatMap fun b => S.map fun c => b+c-a-1).length =
      S.length * S.length := flat_length _ _ (inner a) S
  rw [values,flat_length _ _ mid S]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]

/-- Count all three-point representations with multiplicity. This holds at every cutoff. -/
theorem cubic_count (N : Nat) : N ≤ (members N).length^3 := by
  have cover : List.range N ⊆ values (members N) := by
    intro i hi
    have small : i < N := List.mem_range.mp hi
    obtain ⟨a,ha,b,hb,c,hc,eq⟩ := covers i
    have mem {x} (hx : stage (i+1) x) : x ∈ members N := by
      have bound := (occurs_below hx).2
      exact member_iff.mpr ⟨by omega,i+1,hx⟩
    exact List.mem_flatMap.mpr ⟨a,mem ha,List.mem_flatMap.mpr
      ⟨b,mem hb,List.mem_map.mpr ⟨c,mem hc,by omega⟩⟩⟩
  have h := List.nodup_range.length_le_of_subset cover
  simpa only [List.length_range,count_values] using h

/-- The requested integer density inequalities through k=6, on the same Sidon set. -/
theorem cubic_exponents (k N : Nat) (hk : 2 < k) (h6 : k ≤ 6) (hN : 0 < N) :
    N^(k-2) ≤ (members N).length^(2*k) := by
  let D := (members N).length
  have h : N ≤ D^3 := cubic_count N
  have dp : 0 < D := by
    apply Nat.pos_of_ne_zero
    intro eq
    rw [eq] at h
    omega
  calc
    N^(k-2) ≤ (D^3)^(k-2) := Nat.pow_le_pow_left h _
    _ = D^(3*(k-2)) := (Nat.pow_mul _ _ _).symm
    _ ≤ D^(2*k) := Nat.pow_le_pow_right dp (by omega)

end DenseSidon.Greedy
#print axioms DenseSidon.Greedy.cubic_count
#print axioms DenseSidon.Greedy.cubic_exponents
