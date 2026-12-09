import PronicRangeTree

namespace WilsonCRT
namespace OrderedResidues

/-- The fallback uses the entire list when the splitting budget is exhausted. -/
def chain : List ℕ → Tree
  | [] => .empty
  | x::xs => (Tree.leaf x).join (chain xs)

private theorem chain_valid (xs : List ℕ) : (chain xs).Valid := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact Tree.join_valid trivial ih

private theorem chain_contains {xs : List ℕ} {y : ℕ} (hy : y∈xs) : (chain xs).Has y := by
  induction xs with
  | nil => simp at hy
  | cons x xs ih =>
    rcases List.mem_cons.mp hy with eq | tail
    · exact Or.inl eq.symm
    · exact Or.inr (ih tail)

def balanced : ℕ → List ℕ → Tree
  | 0,xs => chain xs
  | n+1,xs =>
    if xs.length<2 then chain xs else
      let k := xs.length/2
      (balanced n (xs.take k)).join (balanced n (xs.drop k))

theorem balanced_valid (depth : ℕ) (xs : List ℕ) : (balanced depth xs).Valid := by
  induction depth generalizing xs with
  | zero => exact chain_valid _
  | succ d ih =>
    rw [balanced]
    split
    · exact chain_valid _
    · exact Tree.join_valid (ih _) (ih _)

theorem balanced_contains (depth : ℕ) {xs : List ℕ} {y : ℕ} (hy : y∈xs) :
    (balanced depth xs).Has y := by
  induction depth generalizing xs with
  | zero => exact chain_contains hy
  | succ d ih =>
    rw [balanced]
    split
    · exact chain_contains hy
    · let k := xs.length/2
      have member : y ∈ xs.take k ++ xs.drop k := by simpa only [List.take_append_drop] using hy
      rcases List.mem_append.mp member with left | right
      · exact Or.inl (ih left)
      · exact Or.inr (ih right)

def sortedBoxes (depth : ℕ) (ys : List ℕ) : Tree :=
  balanced depth (ys.mergeSort (fun a b => decide (a≤b)))

theorem halfSums_lt {D : ℕ} (positive : 0<D) (c : ℕ → ℕ) (ps : List ℕ)
    {x : ℕ} (hx : x ∈ halfSums D c ps) : x<D := by
  induction ps generalizing x with
  | nil =>
    have zero : x=0 := by simpa [halfSums] using hx
    simpa [zero] using positive
  | cons p ps ih =>
    rcases List.mem_append.mp hx with old | new
    · exact ih old
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp new
      exact Nat.mod_lt _ positive

/-- A reflected closed check over two half-lists is sufficient to verify any
property of every pronic root in the requested window. -/
theorem candidate_checked {L R : List ℕ} {S : Finset ℕ} {c : ℕ → ℕ}
    (cover : S ⊆ L.toFinset ∪ R.toFinset) (prime : ∀ p ∈ S,p.Prime)
    (diagonal : ∀ p ∈ S,p ∣ c p+1) (off : ∀ p ∈ S,∀ q ∈ S,q≠p → p ∣ c q)
    {D m lo hi depth : ℕ} (value : D=∏ p ∈ S,p) (small : m<D)
    (root : ∀ p ∈ S,p ∣ m*(m+1)) (lower : lo≤m) (upper : m≤hi)
    (f : ℕ → Bool)
    (checked :
      let t := sortedBoxes depth (halfSums D c R)
      (halfSums D c L).all (fun x =>
        Tree.intervalAll x lo hi f t &&
        Tree.intervalAll x (D+lo) (D+hi) (fun v=>f (v-D)) t) = true) :
    f m=true := by
  obtain ⟨x,hx,y,hy,repr⟩ := pronic_root_half_pair L R S cover prime c diagonal off value small root
  let t := sortedBoxes depth (halfSums D c R)
  have bounded : t.Valid := balanced_valid _ _
  have has : t.Has y := balanced_contains _ (List.mem_mergeSort.mpr hy)
  have positive : 0<D := by omega
  change (halfSums D c L).all _=true at checked
  have two := List.all_eq_true.mp checked x hx
  have pair := Bool.and_eq_true_iff.mp two
  exact implies_cyclic_check t bounded has (halfSums_lt positive c L hx)
    (halfSums_lt positive c R hy) repr lower upper pair.1 pair.2

#print axioms balanced_contains
#print axioms candidate_checked
end OrderedResidues
end WilsonCRT
