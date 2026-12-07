import W51ReturnWitnesses
import W51RowlandMinimum

namespace W51.ExactMinima
open W51.RightfulReturn (R R_zero)
open W51.EdgeDegree (Common)
open W51.RowlandMinimum (Diff minimum specification adaptive_lower)
open W51.ReturnWitnesses (index physical_witness)

/-- The exact 12-site permutation anchor extends analytically over 64
successive exponents. This theorem covers every time and every inward row. -/
theorem uniform_through_seventy (q : Nat → Bool) (n : Nat) (lo : 7≤n) (hi : n≤70) :
    Common (R q) (2*n-1) n := by
  have dynamics : W51.EdgeDegree.Evolves (R q) := by intro j t; rfl
  have base : Common (R q) 12 6 := fun j hj t => W51.PackedRightful.anchor q j hj t
  have small : n-7<2^6 := by change n-7<64; omega
  have more := W51.EdgeDegree.extend_block (R q) dynamics 12 6 (n-7) (by decide) small base
  have span : 12+(2*(n-7)+1)=2*n-1 := by omega
  have clock : 6+(n-7+1)=n := by omega
  simpa only [span,clock] using more

/-- Successive capacities starting from the kernel-checked twelve-site
return at exponent six: 6, 70, 70+2^70, and so on. -/
def capacity : Nat → Nat
  | 0 => 6
  | s+1 => capacity s + 2^(capacity s)

private theorem capacity_ge : ∀ s, s+6≤capacity s
  | 0 => by decide
  | s+1 => by
    have prev := capacity_ge s
    have pos : 0<2^(capacity s) := Nat.two_pow_pos _
    rw [capacity]
    omega

theorem adaptive_from_twelve (q : Nat → Bool) (s n : Nat) (lo : 6≤n) (hi : n≤capacity s) :
    Common (R q) (2*n-s) n := by
  induction s generalizing n with
  | zero =>
    have eq : n=6 := by change n≤6 at hi; omega
    subst n
    exact fun j hj t => W51.PackedRightful.anchor q j hj t
  | succ s ih =>
    by_cases earlier : n≤capacity s
    · intro j hj
      exact ih n lo earlier j (by omega)
    · let r := capacity s
      let k := n-r-1
      let width := 2*r-s
      have big : s+6≤r := capacity_ge s
      have grow : r<n := by dsimp [r]; omega
      have limit : n≤r+2^r := hi
      have valid : k<2^r := by dsimp [k]; omega
      have two : 2≤width := by dsimp [width]; omega
      have old : Common (R q) width r := ih r (by omega) (Nat.le_refl _)
      have dynamics : W51.EdgeDegree.Evolves (R q) := by intro j t; rfl
      have more := W51.EdgeDegree.extend_block (R q) dynamics width r k two valid old
      have clock : r+(k+1)=n := by dsimp [k]; omega
      have span : width+(2*k+1)=2*n-(s+1) := by dsimp [width,k]; omega
      simpa only [clock,span] using more

private theorem common_lower (n width : Nat) (all : ∀ q, Common (R q) width n) :
    width≤minimum n := by
  obtain ⟨q,bad⟩ := (specification n).1
  by_contra wrong
  have same := all q (minimum n) (by omega) 0
  exact bad (by simpa only [Nat.zero_add] using same)

theorem minimum_through_seventy (n : Nat) (lo : 7≤n) (hi : n≤70) :
    2*n-1≤minimum n := common_lower n _ (fun q => uniform_through_seventy q n lo hi)

private def early (n : Nat) := if n=1 then 0 else if n≤3 then 1 else 2

private theorem small_table : ∀ u : Fin 16, let n := u.val;
    (n=0 → index n=1) ∧
    (1≤n → n≤5 → n≤W51.RightfulRate.capacity (early n) ∧ index n≤2*n+1-early n) ∧
    (n=6 → index n=12) ∧
    (7≤n → index n=2*n-1) := by decide +kernel

/-- Exact minimum over all right-white initial rows with a first black
site, for each of the sixteen exponent indices 0 through 15. -/
theorem all_sixteen (u : Fin 16) : minimum u.val = index u.val := by
  apply Nat.le_antisymm
  · exact (specification u.val).2 _ ⟨W51.ReturnWitnesses.initialRow u.val,physical_witness u⟩
  · obtain ⟨zero,early_cases,six,large⟩ := small_table u
    by_cases z : u.val=0
    · rw [zero z]
      apply common_lower
      intro q j inside t
      have j0 : j=0 := by omega
      subst j
      exact (R_zero q _).trans (R_zero q _).symm
    by_cases low : u.val≤5
    · obtain ⟨capacity,width⟩ := early_cases (by omega) low
      exact Nat.le_trans width (adaptive_lower (early u.val) u.val (by omega) capacity)
    by_cases mid : u.val=6
    · rw [six mid,mid]
      exact common_lower 6 12 (fun q j hj t => W51.PackedRightful.anchor q j hj t)
    · have high : 7≤u.val := by omega
      rw [large high]
      exact minimum_through_seventy u.val high (by have h := u.isLt; omega)

#print axioms uniform_through_seventy
#print axioms adaptive_from_twelve
#print axioms minimum_through_seventy
#print axioms all_sixteen
end W51.ExactMinima
