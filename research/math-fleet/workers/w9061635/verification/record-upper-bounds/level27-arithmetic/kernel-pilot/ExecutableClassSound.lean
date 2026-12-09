import PronicBalancedCheck
import TrialCountSound
import StructuralSortSound

namespace WilsonPrefixKernel
open WilsonCRT WilsonCRT.OrderedResidues

def asTree : Box → Tree
  | .empty => .empty
  | .leaf x => .leaf x
  | .node a b l r => .fork a b (asTree l) (asTree r)

private theorem lower_eq (t : Box) : low t=(asTree t).lower := by cases t <;> rfl
private theorem upper_eq (t : Box) : high t=(asTree t).upper := by cases t <;> rfl

private theorem join_good (l r : Box) (hl : (asTree l).Valid) (hr : (asTree r).Valid) :
    (asTree (join l r)).Valid := by
  cases l <;> cases r <;> first | exact hl | exact hr |
    exact Tree.join_valid hl hr

private theorem join_mem (l r : Box) {y : ℕ}
    (member : (asTree l).Has y ∨ (asTree r).Has y) : (asTree (join l r)).Has y := by
  cases l <;> cases r <;> first | exact member |
    exact member.elim False.elim id | exact member.elim id False.elim

private theorem base_good (xs : List ℕ) : (asTree (base xs)).Valid := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact join_good _ _ trivial ih

private theorem base_mem (xs : List ℕ) {y : ℕ} (member : y∈xs) : (asTree (base xs)).Has y := by
  induction xs with
  | nil => simp at member
  | cons x xs ih =>
    rcases List.mem_cons.mp member with eq | tail
    · exact join_mem (.leaf x) (base xs) (Or.inl eq.symm)
    · exact join_mem (.leaf x) (base xs) (Or.inr (ih tail))

private theorem built_good (depth : ℕ) (xs : List ℕ) : (asTree (build depth xs)).Valid := by
  induction depth generalizing xs with
  | zero => exact base_good _
  | succ d ih =>
    rw [build]
    split
    · exact base_good _
    · exact join_good _ _ (ih _) (ih _)

private theorem built_mem (depth : ℕ) (xs : List ℕ) {y : ℕ} (member : y∈xs) :
    (asTree (build depth xs)).Has y := by
  induction depth generalizing xs with
  | zero => exact base_mem _ member
  | succ d ih =>
    rw [build]
    split
    · exact base_mem _ member
    · let k := xs.length/2
      have both : y ∈ xs.take k ++ xs.drop k := by simpa only [List.take_append_drop] using member
      rcases List.mem_append.mp both with hl | hr
      · exact join_mem _ _ (Or.inl (ih _ hl))
      · exact join_mem _ _ (Or.inr (ih _ hr))

private theorem sums_eq (D : ℕ) (c : ℕ → ℕ) (xs : List ℕ) :
    sums D (xs.map c)=WilsonCRT.halfSums D c xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,sums,WilsonCRT.halfSums,ih]

private theorem probe_eq (t : Box) (x lo hi shift : ℕ) (f : ℕ → Bool) :
    probe x lo hi shift f t=Tree.intervalAll x lo hi (fun s => f (s-shift)) (asTree t) := by
  induction t with
  | empty => rfl
  | leaf y =>
    by_cases a : lo≤x+y <;> by_cases b : x+y≤hi <;>
      simp [probe,asTree,Tree.intervalAll,a,b]
  | node a b l r il ir =>
    by_cases below : x+b<lo <;> by_cases above : hi<x+a <;>
      simp [probe,asTree,Tree.intervalAll,below,above,il,ir]

/-- A checked CRT box returns the supplied Boolean at every represented root. -/
theorem checkWith_true (f : ℕ → Bool) (L R : List ℕ) (S : Finset ℕ) (c : ℕ → ℕ)
    (cover : S ⊆ L.toFinset ∪ R.toFinset) (prime : ∀ p ∈ S,p.Prime)
    (diag : ∀ p ∈ S,p ∣ c p+1) (off : ∀ p ∈ S,∀ q ∈ S,q≠p → p ∣ c q)
    {D lo hi m : ℕ} (value : D=∏p∈S,p) (small : m<D)
    (root : ∀ p∈S,p∣m*(m+1)) (lower : lo≤m) (upper : m≤hi)
    (checked : checkWith f lo hi D (L.map c) (R.map c)=true) : f m=true := by
  obtain ⟨x,hx,y,hy,repr⟩ := WilsonCRT.pronic_root_half_pair L R S cover prime c diag off value small root
  let ys := sortFuel 16 (sums D (R.map c))
  let t := build 16 ys
  have rawX : x∈sums D (L.map c) := by rwa [sums_eq]
  have rawY : y∈ys := (mem_sortFuel 16 (sums D (R.map c)) y).mpr (by rwa [sums_eq])
  change (sums D (L.map c)).all (fun x =>
    probe x lo hi 0 f t && probe x (D+lo) (D+hi) D f t)=true at checked
  have pair := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked x rawX)
  have first : Tree.intervalAll x lo hi f (asTree t)=true := by
    simpa only [probe_eq,Nat.sub_zero] using pair.1
  have second : Tree.intervalAll x (D+lo) (D+hi) (fun v => f (v-D)) (asTree t)=true := by
    simpa only [probe_eq] using pair.2
  have positive : 0<D := by omega
  have pass := implies_cyclic_check (asTree t) (built_good _ _) (built_mem _ _ rawY)
    (halfSums_lt positive c L hx) (halfSums_lt positive c R hy) repr lower upper first second
  exact pass

/-- A closed class certificate rejects every represented pronic root. -/
theorem reject_class (L R ps : List ℕ) (S : Finset ℕ) (c : ℕ → ℕ)
    (cover : S ⊆ L.toFinset ∪ R.toFinset) (prime : ∀ p ∈ S,p.Prime)
    (diag : ∀ p ∈ S,p ∣ c p+1) (off : ∀ p ∈ S,∀ q ∈ S,q≠p → p ∣ c q)
    {D k lo hi m : ℕ} (value : D=∏p∈S,p) (pos : 0<m) (small : m<D)
    (root : ∀ p∈S,p∣m*(m+1)) (lower : lo≤m) (upper : m≤hi)
    (allPrime : ∀ p∈ps,p.Prime) (sorted : ps.Pairwise (·<·)) (domain : Covered ps (m*(m+1)))
    (checked : check k lo hi D (L.map c) (R.map c) ps=true) :
    (m*(m+1)).primeFactors.card<k := by
  have passed := checkWith_true (fun v => rejectRemaining ps k (v*(v+1))) L R S c
    cover prime diag off value small root lower upper checked
  exact rejectRemaining_sound ps (by positivity) allPrime sorted domain passed

#print axioms checkWith_true
#print axioms reject_class
end WilsonPrefixKernel
