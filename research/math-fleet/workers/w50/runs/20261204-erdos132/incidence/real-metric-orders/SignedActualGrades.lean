import SignedColorCapacity

open Finset
open scoped BigOperators Classical
namespace Erdos132.SignedActualGrades
open SignedValuationLevel SignedKrullLevel SignedColorCapacity

variable {K G D : Type*} [Field K] [LinearOrderedCommGroupWithZero G]

/-- All realized nonzero displacement values, ordered with deepest first. -/
noncomputable def grades (v : Valuation K G) (S : Finset K) : Finset G :=
  S.offDiag.image (fun p => v (p.2-p.1))

theorem mem_grades (v : Valuation K G) (S : Finset K) {g : G} :
    g∈grades v S ↔ ∃ x∈S,∃ y∈S,y≠x ∧ v (y-x)=g := by
  classical
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,off,eq⟩ := mem_image.mp h
    obtain ⟨mx,my,ne⟩ := mem_offDiag.mp off
    exact ⟨x,mx,y,my,ne.symm,eq⟩
  · rintro ⟨x,mx,y,my,ne,eq⟩
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨mx,my,ne.symm⟩,eq⟩

/-- A physical label determines a unique actual Krull grade. A single ratio
witness suffices; no finiteness of the equal-length rotation group is used. -/
theorem color_has_one_grade (v : Valuation K G) (S : Finset K) (color : K→K→D) (d : D)
    {x y : K} (hx : x∈S) (hy : y∈S) (diff : y≠x) (ref : color x y=d)
    (signed : ∀ a∈S,∀ b∈S,b≠a → color a b=d → SignedRatio v (b-a) (y-x)) :
    ∃! g : G, g∈grades v S ∧ ∀ a∈S,∀ b∈S,b≠a → color a b=d → v (b-a)=g := by
  refine ⟨v (y-x),⟨(mem_grades v S).mpr ⟨x,hx,y,hy,diff,rfl⟩,?_⟩,?_⟩
  · intro a ha b hb ab dEq
    exact ratio_value v (signed a ha b hb ab dEq)
  · intro g h
    exact (h.2 x hx y hy diff ref).symm

theorem selected_children (v : Valuation K G) (S : Finset K) (old : Finset G)
    (remain : (grades v S \ old).Nonempty) {e x y : K} (nz : e≠0)
    (next : v e=(grades v S \ old).min' remain)
    (mx : x∈S) (my : y∈S) (ne : y≠x)
    (same : parent v e y=parent v e x ∧ digit v e nz y=digit v e nz x) :
    v (y-x)∈old := by
  classical
  have lower := (same_child v e nz x y).mp same
  have mem : v (y-x)∈grades v S := (mem_grades v S).mpr ⟨x,mx,y,my,ne,rfl⟩
  by_contra out
  have kept : v (y-x)∈grades v S \ old := mem_sdiff.mpr ⟨mem,out⟩
  have above := Finset.min'_le (grades v S \ old) _ kept
  rw [←next] at above
  exact (not_lt_of_ge above) lower

/-- All actual deepest colors are rare under the original unordered-pair
convention. The equality with a degree sum is proved in SignedColorCapacity. -/
theorem deepest_unordered (v : Valuation K G) (S : Finset K) (color : K→K→D) (d : D)
    {e : K} (ne : e≠0) (realized : (grades v S).Nonempty)
    (deep : v e=(grades v S).min' realized)
    (signed : ∀ x∈S,∀ y∈S,y≠x → color x y=d → SignedRatio v (y-x) e) :
    pairCount S color d≤S.card := by
  classical
  have separated (x : K) (mx : x∈S) (y : K) (my : y∈S)
      (pa : parent v e x=parent v e y) (di : digit v e ne x=digit v e ne y) : x=y := by
    by_contra different
    have val := (mem_grades v S).mpr ⟨x,mx,y,my,Ne.symm different,rfl⟩
    have lo := Finset.min'_le (grades v S) _ val
    rw [←deep] at lo
    exact (not_lt_of_ge lo) ((same_child v e ne x y).mp ⟨pa.symm,di.symm⟩)
  have cap (p : Set K) (a : Residue v) : (child S (parent v e) (digit v e ne) p a).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨mx,px,dx⟩ := mem_filter.mp hx
    obtain ⟨my,py,dy⟩ := mem_filter.mp hy
    exact separated x mx y my (px.trans py.symm) (dx.trans dy.symm)
  have budget := bank_capacity S {d} color (parent v e) (digit v e ne)
    (displacement v e ne e le_rfl) 1 cap (fun x mx y my diff h => by
      have dEq := Finset.mem_singleton.mp h
      exact actual_signed_bank v ne rfl x y (signed x mx y my diff dEq))
  simp only [Finset.sum_singleton,one_mul] at budget
  unfold pairCount
  omega

/-- Given the ordinary planar one-rare premise, every deepest edge has
the physical diameter label D₀. This also describes every pair in a child
at the next actual value. -/
theorem second_children_diameter (v : Valuation K G) (S : Finset K) (color : K→K→D) (D₀ : D)
    (seen : (grades v S).Nonempty) (first : G)
    (hfirst : first=(grades v S).min' seen) (more : (grades v S \ {first}).Nonempty)
    {e x y : K} (nz : e≠0) (next : v e=(grades v S \ {first}).min' more)
    (mx : x∈S) (my : y∈S) (ne : y≠x)
    (same : parent v e y=parent v e x ∧ digit v e nz y=digit v e nz x)
    (ratios : ∀a∈S,∀b∈S,b≠a → color a b=color x y → SignedRatio v (b-a) (y-x))
    (only : pairCount S color (color x y)≤S.card → color x y=D₀) : color x y=D₀ := by
  have old := selected_children v S {first} more nz next mx my ne same
  have deep : v (y-x)=(grades v S).min' seen := (Finset.mem_singleton.mp old).trans hfirst
  exact only (deepest_unordered v S color _ (sub_ne_zero.mpr ne) seen deep ratios)

/-- All pairs in any child of the third realized value belong to one of
the two previously classified grades. -/
theorem third_children (v : Valuation K G) (S : Finset K) (g₁ g₂ : G)
    (more : (grades v S \ {g₁,g₂}).Nonempty) {e x y : K} (nz : e≠0)
    (next : v e=(grades v S \ {g₁,g₂}).min' more) (mx : x∈S) (my : y∈S) (ne : y≠x)
    (same : parent v e y=parent v e x ∧ digit v e nz y=digit v e nz x) :
    v (y-x)=g₁ ∨ v (y-x)=g₂ := by
  simpa only [Finset.mem_insert,Finset.mem_singleton] using
    selected_children v S {g₁,g₂} more nz next mx my ne same

end Erdos132.SignedActualGrades

#print axioms Erdos132.SignedActualGrades.color_has_one_grade
#print axioms Erdos132.SignedActualGrades.second_children_diameter
#print axioms Erdos132.SignedActualGrades.third_children
