import ConvexUnion
import SeparatedInteriors

namespace W241Bounds.OrderedRun

open W40Coloring

def InRun (xs : List Point) (p : Point) : Prop :=
  ∃ i, i < xs.length ∧ entry xs i = p

private theorem index_eq_of_entry_eq {h : Coloring} {s : Bool} {xs : List Point}
    (run : OrderedMonochromatic h s xs) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (eq : entry xs i = entry xs j) : i = j := by
  by_cases before : i < j
  · have lt := run.1 i j before hj
    rw [eq] at lt
    exact (Nat.lt_irrefl _ lt).elim
  by_cases after : j < i
  · have lt := run.1 j i after hi
    rw [eq] at lt
    exact (Nat.lt_irrefl _ lt).elim
  omega

private theorem index_lt_of_entry_lt {h : Coloring} {s : Bool} {xs : List Point}
    (run : OrderedMonochromatic h s xs) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (lt : entry xs i < entry xs j) : i < j := by
  by_cases before : i < j
  · exact before
  by_cases after : j < i
  · exact (Nat.lt_asymm lt (run.1 j i after hi)).elim
  have eq : i = j := by omega
  subst j
  exact (Nat.lt_irrefl _ lt).elim

private theorem run_triple {h : Coloring} {s : Bool} {xs : List Point}
    (run : OrderedMonochromatic h s xs) {x y z : Point}
    (hx : InRun xs x) (hy : InRun xs y) (hz : InRun xs z)
    (xy : x < y) (yz : y < z) : h x y z = s := by
  obtain ⟨i, ib, rfl⟩ := hx
  obtain ⟨j, jb, rfl⟩ := hy
  obtain ⟨k, kb, rfl⟩ := hz
  exact run.2 i j k (index_lt_of_entry_lt run ib jb xy) (index_lt_of_entry_lt run jb kb yz) kb

private theorem run_bounds {h : Coloring} {s : Bool} {xs : List Point}
    (run : OrderedMonochromatic h s xs) {p : Point} (hp : InRun xs p) :
    entry xs 0 ≤ p ∧ p ≤ entry xs (xs.length - 1) := by
  obtain ⟨i, ib, rfl⟩ := hp
  constructor
  · by_cases zero : i = 0
    · subst i
      exact Nat.le_refl _
    · exact Nat.le_of_lt (run.1 0 i (by omega) ib)
  · by_cases last : i = xs.length - 1
    · subst i
      exact Nat.le_refl _
    · exact Nat.le_of_lt (run.1 i (xs.length - 1) (by omega) (by omega))

/-- Enumerate the entire first chain, followed by the interior of the second. -/
def combined (xs ys : List Point) (i : Nat) : Point :=
  if i < xs.length then entry xs i else entry ys (i - xs.length + 1)

private theorem combined_injective {h : Coloring} {xs ys : List Point}
    (neg : OrderedMonochromatic h false xs) (pos : OrderedMonochromatic h true ys)
    (nx : 1 < xs.length) (ny : 1 < ys.length)
    (first : entry xs 0 = entry ys 0)
    (last : entry xs (xs.length - 1) = entry ys (ys.length - 1)) :
    ∀ i j : Fin (xs.length + ys.length - 2), combined xs ys i.val = combined xs ys j.val → i = j := by
  intro i j eq
  apply Fin.ext
  have ib := i.isLt
  have jb := j.isLt
  by_cases ix : i.val < xs.length <;> by_cases jx : j.val < xs.length
  · exact index_eq_of_entry_eq neg ix jx (by simpa [combined, ix, jx] using eq)
  · have shared : entry xs i.val = entry ys (j.val - xs.length + 1) := by
      simpa [combined, ix, jx] using eq
    rcases shared_entry_is_common_endpoint neg pos nx ny first last ix (by omega) shared with q | q <;> omega
  · have shared : entry xs j.val = entry ys (i.val - xs.length + 1) := by
      simpa [combined, ix, jx] using eq.symm
    rcases shared_entry_is_common_endpoint neg pos nx ny first last jx (by omega) shared with q | q <;> omega
  · have same := index_eq_of_entry_eq pos (i := i.val - xs.length + 1)
      (j := j.val - xs.length + 1) (by omega) (by omega) (by simpa [combined, ix, jx] using eq)
    omega

/-- An injection enumerates exactly the requested number of distinct vertices.
Every ordered triple has the endpoint orientation of its middle vertex. -/
def ConvexWitness (h : Coloring) (count bound : Nat) : Prop :=
  ∃ (lo hi : Point) (f : Fin count → Point), (∀ i j, f i = f j → i = j) ∧
    (∀ i, lo ≤ f i ∧ f i ≤ hi) ∧ hi.val - lo.val ≤ bound ∧
    ∀ i j k, f i < f j → f j < f k → h (f i) (f j) (f k) = h lo (f j) hi

theorem convex_witness_of_joined {h : Coloring} (packet : Packet h) {n m bound : Nat}
    (hn : 2 ≤ n) (hm : 2 ≤ m) (joined : Joined h n m bound) :
    ConvexWitness h (n + m - 2) bound := by
  obtain ⟨a,b,xs,ys,nx,ny,xh,yh,xl,yl,span,neg,pos⟩ := joined
  subst n
  subst m
  have hx0 : entry xs 0 = a := congrArg (fun o : Option Point => o.getD 0)
    ((List.head?_eq_getElem? (l := xs)).symm.trans xh)
  have hy0 : entry ys 0 = a := congrArg (fun o : Option Point => o.getD 0)
    ((List.head?_eq_getElem? (l := ys)).symm.trans yh)
  have hxl : entry xs (xs.length - 1) = b := congrArg (fun o : Option Point => o.getD 0)
    ((List.getLast?_eq_getElem? (l := xs)).symm.trans xl)
  have hyl : entry ys (ys.length - 1) = b := congrArg (fun o : Option Point => o.getD 0)
    ((List.getLast?_eq_getElem? (l := ys)).symm.trans yl)
  let side : Bool → Point → Prop := fun t => if t then InRun ys else InRun xs
  have mono : ConvexGeometry.MonochromaticSides h side := by
    intro t x y z hx hy hz xy yz
    cases t with
    | false => exact run_triple neg hx hy hz xy yz
    | true => exact run_triple pos hx hy hz xy yz
  have ends : ∀ t, side t a ∧ side t b := by
    intro t
    cases t with
    | false => exact ⟨⟨0, by omega, hx0⟩, ⟨xs.length - 1, by omega, hxl⟩⟩
    | true => exact ⟨⟨0, by omega, hy0⟩, ⟨ys.length - 1, by omega, hyl⟩⟩
  have bounds : ∀ t p, side t p → a ≤ p ∧ p ≤ b := by
    intro t p hp
    cases t with
    | false => simpa only [hx0, hxl] using run_bounds neg hp
    | true => simpa only [hy0, hyl] using run_bounds pos hp
  let f := fun i : Fin (xs.length + ys.length - 2) => combined xs ys i.val
  have covered : ∀ i, ∃ t, side t (f i) := by
    intro i
    have ib := i.isLt
    by_cases low : i.val < xs.length
    · exact ⟨false, i.val, low, by simp [f, combined, low]⟩
    · exact ⟨true, i.val - xs.length + 1, by omega, by simp [f, combined, low]⟩
  refine ⟨a, b, f, combined_injective neg pos (by omega) (by omega)
    (hx0.trans hy0.symm) (hxl.trans hyl.symm), ?_, span, ?_⟩
  · intro i
    obtain ⟨t, ht⟩ := covered i
    exact bounds t _ ht
  · intro i j k xy yz
    exact ConvexGeometry.chain_union_convex packet mono ends bounds (covered i) (covered j) (covered k) xy yz

/-- Either admissible H2 chain pattern supplies six distinct vertices in convex position. -/
theorem six_vertices_of_H2_chains {h : Coloring} (packet : Packet h)
    (chains : Joined h 4 4 11 ∨ Joined h 5 3 12) :
    ConvexWitness h 6 11 ∨ ConvexWitness h 6 12 := by
  rcases chains with four | five
  · exact Or.inl (convex_witness_of_joined packet (by decide) (by decide) four)
  · exact Or.inr (convex_witness_of_joined packet (by decide) (by decide) five)

#print axioms convex_witness_of_joined
#print axioms six_vertices_of_H2_chains

end W241Bounds.OrderedRun
