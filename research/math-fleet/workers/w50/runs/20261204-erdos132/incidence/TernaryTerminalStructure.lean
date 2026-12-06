import DyadicRare
import EisensteinTernary

namespace Erdos132.TernaryTerminalStructure

open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open Erdos132.EisensteinTernary
open scoped Classical BigOperators

/-- Two equal prefixes agree at every strictly earlier digit. -/
theorem trit_of_prefix (k j : ℕ) (x y : Site) (lt : j<k) (eq : address k x=address k y) :
    tritAt j x=tritAt j y := by
  induction k generalizing j x y with
  | zero => omega
  | succ k ih =>
    have row : digit x = digit y ∧ address k (shift x) = address k (shift y) := by
      simpa [address] using eq
    cases j with
    | zero => exact row.1
    | succ j => exact ih j (shift x) (shift y) (by omega) row.2

noncomputable def realized (A : Finset Plane) : Finset ℝ := by
  classical
  exact A.offDiag.image (fun p => dist p.1 p.2)

/-- In a top occupied grade a parent assigns different trits to all its sites. -/
theorem last_pair (A : Finset Plane) (site : Plane → Site) (square : ℝ → ℤ)
    (distinct : ∀ x ∈ A, ∀ y ∈ A, x≠y → normSq (site x) (site y)≠0)
    (metric : ∀ x ∈ A, ∀ y ∈ A, square (dist x y)=normSq (site x) (site y))
    (k : ℕ) (top : ∀ d ∈ realized A, grade (square d) ≤ k)
    (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) (ne : x≠y)
    (same : address k (site x) = address k (site y)) :
    grade (square (dist x y))=k ∧ tritAt k (site x) ≠ tritAt k (site y) := by
  let j := grade (square (dist x y))
  have rule (s : ℕ) : j=s ↔ address s (site x)=address s (site y) ∧
      tritAt s (site x)≠tritAt s (site y) := by
    dsimp [j]
    rw [metric x hx y hy]
    exact grade_iff s _ _ (distinct x hx y hy ne)
  have le : j ≤ k := top _ (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩)
  have eq : j=k := by
    by_contra diff
    exact ((rule j).mp rfl).2 (trit_of_prefix k j _ _ (by omega) same)
  exact ⟨eq,((rule k).mp eq).2⟩

/-- A length supported within disjoint blocks that have at most one vertex
of each of three colours is used at most n times. -/
theorem three_per_block {ι : Type*} (A : Finset Plane) (group : Plane → ι)
    (colour : Plane → Fin 3)
    (different : ∀ x ∈ A, ∀ y ∈ A, x≠y → group x=group y → colour x≠colour y)
    (d : ℝ) (inside : ∀ x ∈ A, ∀ y ∈ A, x≠y → dist x y=d → group x=group y) :
    pairMultiplicity A d ≤ A.card := by
  classical
  let E := A.offDiag.filter (fun e => dist e.1 e.2=d)
  have degree (a : Plane) (ha : a∈A) : (E.filter (fun e => e.1=a)).card ≤ 2 := by
    let S := E.filter (fun e => e.1=a)
    have edge {p : Plane×Plane} (hp : p∈S) : p.1=a ∧ p.2∈A ∧
        group p.2=group a ∧ colour p.2≠colour a := by
      obtain ⟨he,ea⟩ := mem_filter.mp hp
      obtain ⟨ho,ed⟩ := mem_filter.mp he
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp ho
      have eq := inside _ hx _ hy ne ed
      have cd := different _ hx _ hy ne eq
      exact ⟨ea,hy,ea ▸ eq.symm,ea ▸ Ne.symm cd⟩
    have h := card_le_card_of_injOn (s:=S) (t:=(univ : Finset (Fin 3)).erase (colour a))
      (fun p => colour p.2) (fun p hp => mem_erase.mpr ⟨(edge hp).2.2.2,mem_univ _⟩) (by
        intro p hp q hq eq
        have ep := edge hp
        have eq' := edge hq
        apply Prod.ext (ep.1.trans eq'.1.symm)
        by_contra diff
        exact different _ ep.2.1 _ eq'.2.1 diff (ep.2.2.1.trans eq'.2.2.1.symm) eq)
    simpa [card_erase_of_mem (mem_univ (colour a))] using h
  have h : E.card ≤ 2*A.card := calc
    E.card = ∑ a ∈ A, (E.filter fun e => e.1=a).card :=
      card_eq_sum_card_fiberwise (fun e he => (mem_offDiag.mp (mem_filter.mp he).1).1)
    _ ≤ ∑ _a ∈ A, 2 := sum_le_sum degree
    _ = 2*A.card := by simp [Nat.mul_comm]
  exact Nat.div_le_of_le_mul h

/-- Every length at the highest occupied Eisenstein norm grade is rare. -/
theorem terminal_rare (A : Finset Plane) (site : Plane → Site) (square : ℝ → ℤ)
    (distinct : ∀ x ∈ A, ∀ y ∈ A, x≠y → normSq (site x) (site y)≠0)
    (metric : ∀ x ∈ A, ∀ y ∈ A, square (dist x y)=normSq (site x) (site y))
    (k : ℕ) (top : ∀ d ∈ realized A, grade (square d) ≤ k)
    (d : ℝ) (mem : d∈realized A) (atTop : grade (square d)=k) : d∈rareDistances A := by
  classical
  let colour (x : Plane) : Fin 3 := ⟨(tritAt k (site x)).toNat,by have := trit_range k (site x); omega⟩
  refine mem_filter.mpr ⟨mem,CollinearRare.realized_pos mem,?_⟩
  refine three_per_block A (fun x => address k (site x)) colour ?_ d ?_
  · intro x hx y hy ne same eq
    have val := congrArg Fin.val eq
    change (tritAt k (site x)).toNat = (tritAt k (site y)).toNat at val
    have tx := trit_range k (site x)
    have ty := trit_range k (site y)
    exact (last_pair A site square distinct metric k top x hx y hy ne same).2 (by omega)
  · intro x hx y hy ne eq
    have g : grade (normSq (site x) (site y))=k := by rw [← metric x hx y hy, eq, atTop]
    exact ((grade_iff k _ _ (distinct x hx y hy ne)).mp g).1

/-- If D is the only rare length, the D graph is exactly the disjoint union
of the cliques on the final occupied ternary parent blocks. -/
theorem same_parent_iff (A : Finset Plane) (site : Plane → Site) (square : ℝ → ℤ)
    (distinct : ∀ x ∈ A, ∀ y ∈ A, x≠y → normSq (site x) (site y)≠0)
    (metric : ∀ x ∈ A, ∀ y ∈ A, square (dist x y)=normSq (site x) (site y))
    (k : ℕ) (top : ∀ d ∈ realized A, grade (square d) ≤ k)
    (occupied : ∃ d ∈ realized A, grade (square d)=k)
    (D : ℝ) (only : rareDistances A={D}) (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A)
    (ne : x≠y) : dist x y = D ↔ address k (site x)=address k (site y) := by
  classical
  obtain ⟨d,mem,eq⟩ := occupied
  have rd := terminal_rare A site square distinct metric k top d mem eq
  rw [only,mem_singleton] at rd
  subst d
  constructor
  · intro h
    have g : grade (normSq (site x) (site y))=k := by rw [← metric x hx y hy, h, eq]
    exact ((grade_iff k _ _ (distinct x hx y hy ne)).mp g).1
  · intro h
    have e := (last_pair A site square distinct metric k top x hx y hy ne h).1
    have r := terminal_rare A site square distinct metric k top (dist x y)
      (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩) e
    simpa [only] using r

end Erdos132.TernaryTerminalStructure
#print axioms Erdos132.TernaryTerminalStructure.trit_of_prefix
#print axioms Erdos132.TernaryTerminalStructure.last_pair
#print axioms Erdos132.TernaryTerminalStructure.three_per_block
#print axioms Erdos132.TernaryTerminalStructure.terminal_rare
#print axioms Erdos132.TernaryTerminalStructure.same_parent_iff
