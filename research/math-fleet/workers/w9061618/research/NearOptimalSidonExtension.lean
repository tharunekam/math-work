import ForbiddenDifferenceDeletion
import Mathlib.Tactic

/-!
Translation and removal of forbidden differences extend a prescribed Sidon prefix
by any finite Sidon block. The number lost is bounded by the old diameter, even
when the new block is concentrated on an interval of nearly optimal length.
-/

namespace DenseSidon.Blocks
open DenseSidon.Greedy

/-- Insert an arbitrary finite block of width M with a loss of at most D points.
The initial set is recovered on the entire interval [0,D]. -/
theorem extend_by_dense_block (P Q : Finset ℕ) (D M : ℕ) (size : D≤M)
    (old : ∀ x ∈ P, 0<x ∧ x≤D) (bounded : ∀ x ∈ Q, x≤M)
    (ps : Sidon (fun x => x ∈ P)) (qs : Sidon (fun x => x ∈ Q)) :
    ∃ S : Finset ℕ, P ⊆ S ∧ (∀ x≤D, x∈S ↔ x∈P) ∧
      (∀ x∈S, 0<x ∧ x≤2*M+D+1) ∧ Sidon (fun x => x ∈ S) ∧
      Q.card ≤ S.card+D := by
  classical
  let L := M+D+1
  let T := Q.image (L+·)
  let F := (Finset.range D).image Nat.succ
  have tcard : T.card=Q.card := Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  have fcard : F.card ≤ D := Finset.card_image_le.trans (Finset.card_range D).le
  have tb (x : ℕ) (hx : x∈T) : L≤x ∧ x≤L+M := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have h := bounded i hi
    omega
  have ts : Sidon (fun x => x∈T) := by
    intro a b c d ha hb hc hd eq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hd
    rcases qs i j k l hi hj hk hl (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  obtain ⟨R,sub,card,rs,avoid⟩ := prune_forbidden_differences T F ts
  have rb (x : ℕ) (hx : x∈R) := tb x (sub hx)
  have noCross (t : ℕ) (lower : positiveDifference (fun x => x∈P) t)
      (upper : positiveDifference (fun x => x∈R) t) : False := by
    obtain ⟨a,b,ha,hb,lt,rfl⟩ := lower
    have small := (old b hb).2
    have pos := (old a ha).1
    exact avoid _ (Finset.mem_image.mpr
      ⟨b-a-1,Finset.mem_range.mpr (by omega),by omega⟩) upper
  have both := sidon_union_of_separated_sum_bands (lo:=1) (hi:=D) (lo':=L) (hi':=L+M)
    ps rs (fun x hx => old x hx) rb (by dsimp [L]; omega) (by dsimp [L]; omega) noCross
  refine ⟨P∪R, Finset.subset_union_left, ?_, ?_, ?_, ?_⟩
  · intro x hx
    constructor
    · intro hs
      rcases Finset.mem_union.mp hs with h | h
      · exact h
      · have hh := (rb x h).1
        dsimp [L] at hh; omega
    · exact Finset.mem_union_left _
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · have ⟨pos,small⟩ := old x h
      exact ⟨pos,by omega⟩
    · have h := rb x h
      dsimp [L] at h
      omega
  · simpa only [Finset.mem_union] using both
  · have more : R.card ≤ (P∪R).card := Finset.card_le_card Finset.subset_union_right
    omega

/-- A (p-1)-point Sidon block in width p(p-1) retains the fraction (K-1)/K
of p points, while fitting entirely below 2p². All earlier positive points
and all earlier omissions are preserved. -/
theorem extend_by_near_square_block (P Q : Finset ℕ) (D p K : ℕ)
    (two : 2≤K) (large : K*(D+1)≤p) (qcard : Q.card+1=p)
    (old : ∀ x∈P, 0<x ∧ x≤D) (bounded : ∀ x∈Q, x≤p*(p-1))
    (ps : Sidon (fun x => x∈P)) (qs : Sidon (fun x => x∈Q)) :
    ∃ S : Finset ℕ, P ⊆ S ∧ (∀ x≤D, x∈S ↔ x∈P) ∧
      (∀ x∈S, 0<x ∧ x≤2*p^2) ∧ Sidon (fun x => x∈S) ∧
      (K-1)*p ≤ K*S.card := by
  have gap : D+1≤p := (by simpa using
    Nat.mul_le_mul_right (D+1) (show 1≤K by omega) : D+1≤K*(D+1)).trans large
  have pp : 1≤p := by omega
  have width : D ≤ p*(p-1) := by
    have le := Nat.mul_le_mul_right (p-1) pp
    simp only [Nat.one_mul] at le
    omega
  obtain ⟨S,includeP,prefix,bnd,sidon,count⟩ :=
    extend_by_dense_block P Q D (p*(p-1)) width old bounded ps qs
  refine ⟨S,includeP,prefix,?_,sidon,?_⟩
  · intro x hx
    have ⟨pos,hi⟩ := bnd x hx
    have sub : p-1+1=p := by omega
    have mul := congrArg (p*·) sub
    simp only [Nat.mul_add,Nat.mul_one] at mul
    exact ⟨pos,by nlinarith⟩
  · have total : p ≤ S.card+(D+1) := by omega
    have h := Nat.mul_le_mul_left K total
    have pred : K-1+1=K := by omega
    have mul := congrArg (·*p) pred
    simp only [Nat.mul_add] at h
    simp only [Nat.add_mul,Nat.one_mul] at mul
    omega

end DenseSidon.Blocks

#print axioms DenseSidon.Blocks.extend_by_dense_block
#print axioms DenseSidon.Blocks.extend_by_near_square_block
