prelude
import AlterationCount
import Init.Classical
import Init.Data.List.Nat.Range

namespace DenseSidon.MixedRadix

/-- Each witness records at most one sufficiently large prime at its height. -/
noncomputable def divisorOwners (P : Nat → Prop) (B : Nat) (xs : List Int) : List Nat := by
  classical
  exact xs.map (fun s => if h : ∃ p : Nat, P p ∧ B≤p ∧ (p:Int) ∣ s then Classical.choose h else 0)

theorem divisorOwners_length (P : Nat → Prop) (B : Nat) (xs : List Int) :
    (divisorOwners P B xs).length=xs.length := List.length_map _

theorem divisorOwners_mem {P : Nat → Prop} {B p : Nat} {w : Int} {xs : List Int}
    (pairwise : ∀ p q, P p → P q → p≠q → Nat.Coprime p q)
    (hp : P p) (lo : B≤p) (div : (p:Int) ∣ w) (mem : w∈xs)
    (nz : w≠0) (cap : w.natAbs<B*B) : p∈divisorOwners P B xs := by
  classical
  let ex : ∃ n : Nat, P n ∧ B≤n ∧ (n:Int) ∣ w := ⟨p,hp,lo,div⟩
  change p∈List.map _ xs
  apply List.mem_map.mpr
  refine ⟨w,mem,?_⟩
  rw [dif_pos ex]
  have hx := Classical.choose_spec ex
  by_cases eq : Classical.choose ex=p
  · exact eq
  · exact False.elim (unique_large_divisor nz hx.2.1 lo cap (pairwise _ _ hx.1 hp eq) hx.2.2 div)

private theorem flatMap_bound {α β : Type} (f : α → List β) (xs : List α) (cap : Nat)
    (h : ∀ x, x∈xs → (f x).length≤cap) : (xs.flatMap f).length≤xs.length*cap := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have first := h a (List.mem_cons_self ..)
    have rest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

noncomputable def allHeightOwners (table : Nat → Nat → List Nat) (K : Nat) : List Nat :=
  (List.range (K+1)).flatMap fun k =>
    (List.range (k+1)).flatMap fun s => if 577*(s*s)<408*(k*k) then table k s else []

theorem allHeightOwners_mem {table : Nat → Nat → List Nat} {s k K p : Nat} (hk : k≤K) (hs : s≤k)
    (ratio : 577*(s*s)<408*(k*k)) (hit : p∈table k s) : p∈allHeightOwners table K := by
  apply List.mem_flatMap.mpr
  refine ⟨k,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ⟨s,List.mem_range.mpr (by omega),?_⟩⟩
  simpa only [if_pos ratio] using hit

theorem allHeightOwners_size (table : Nat → Nat → List Nat) (K : Nat)
    (h : ∀ k, k≤K → ∀ s, s≤k → 577*(s*s)<408*(k*k) → (table k s).length≤2^(239*(k*k)/577+2)) :
    (allHeightOwners table K).length ≤ (K+1)*(K+1)*2^(239*(K*K)/577+2) := by
  let H := 2^(239*(K*K)/577+2)
  unfold allHeightOwners
  have rows (k : Nat) (hk : k∈List.range (K+1)) :
      ((List.range (k+1)).flatMap fun s => if 577*(s*s)<408*(k*k) then table k s else []).length ≤ (K+1)*H := by
    have kK : k≤K := by have v := List.mem_range.mp hk; omega
    have sq := Nat.mul_le_mul kK kK
    have exponent : 239*(k*k)/577+2≤239*(K*K)/577+2 := by omega
    have one (s : Nat) (hs : s∈List.range (k+1)) :
        (if 577*(s*s)<408*(k*k) then table k s else []).length≤H := by
      by_cases hr : 577*(s*s)<408*(k*k)
      · rw [if_pos hr]
        have small := List.mem_range.mp hs
        exact Nat.le_trans (h k kK s (by omega) hr) (Nat.pow_le_pow_right (by decide) exponent)
      · simp [hr]
    have localBound := flatMap_bound _ _ H one
    rw [List.length_range] at localBound
    exact Nat.le_trans localBound (Nat.mul_le_mul_right H (by omega))
  have all := flatMap_bound _ _ ((K+1)*H) rows
  rw [List.length_range,←Nat.mul_assoc] at all
  exact all

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.divisorOwners_mem
#print axioms DenseSidon.MixedRadix.allHeightOwners_size
