module
prelude
public import FullSchurCellPalette
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos41.FullSchurCellCounts
open SchurCellPacking FullSchurCellPalette
open scoped BigOperators

private theorem ascending (X Y : Finset Nat) (ord : ∀ x∈X,∀ y∈Y,x≤y) :
    ((X ×ˢ Y).filter (fun p => p.1≤p.2)).card=X.card*Y.card := by
  have eq : (X ×ˢ Y).filter (fun p => p.1≤p.2)=X ×ˢ Y := by
    ext p
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).1
    · intro h
      obtain ⟨x,y⟩ := Finset.mem_product.mp h
      exact Finset.mem_filter.mpr ⟨h,ord p.1 x p.2 y⟩
  rw [eq,Finset.card_product]

private theorem symmetric (X : Finset Nat) :
    ((X ×ˢ X).filter (fun p => p.1≤p.2)).card=(X.card+1).choose 2 := by
  let P := (X ×ˢ X).filter (fun p => p.1<p.2)
  have dis : Disjoint X.diag P := by
    apply Finset.disjoint_left.mpr
    intro p h₁ h₂
    have eq := (Finset.mem_diag.mp h₁).2
    have lt := (Finset.mem_filter.mp h₂).2
    omega
  have eq : (X ×ˢ X).filter (fun p => p.1≤p.2) = X.diag∪P := by
    ext p
    constructor
    · intro h
      obtain ⟨mem,le⟩ := Finset.mem_filter.mp h
      rcases lt_or_eq_of_le le with lt|same
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,lt⟩)
      · exact Finset.mem_union_left _ (Finset.mem_diag.mpr ⟨(Finset.mem_product.mp mem).1,same⟩)
    · intro h
      rcases Finset.mem_union.mp h with same|proper
      · obtain ⟨m,e⟩ := Finset.mem_diag.mp same
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨m,e ▸ m⟩,e.le⟩
      · obtain ⟨m,lt⟩ := Finset.mem_filter.mp proper
        exact Finset.mem_filter.mpr ⟨m,lt.le⟩
  have pc : P.card=X.card.choose 2 := Finset.card_product_filter_lt
  rw [eq,Finset.card_union_of_disjoint dis,Finset.diag_card,pc,Nat.choose_succ_succ' X.card 1,
    Nat.choose_one_right]

private theorem before {A : Set Nat} {T i j x y : Nat} (ij : i<j)
    (xm : x∈cell A T i) (ym : y∈cell A T j) : x<y := by
  have xh := (member.mp xm).2.2
  have yl := (member.mp ym).2.1
  have order := Nat.mul_le_mul_right T (show i+1≤j by omega)
  rw [Nat.add_mul,Nat.one_mul] at order
  omega

private theorem erased_elsewhere {A : Set Nat} {T i j z : Nat} (ij : i≠j)
    (hz : z∈cell A T j) : (cell A T i).erase z=cell A T i :=
  Finset.erase_eq_of_notMem (fun h => ij (label_unique h hz))

theorem zero_zero (A : Set Nat) (T : Nat) :
    (records A T 0 0).card=(cell A T 0).card*(cell A T 0).card.choose 2 := by
  rw [records,Finset.card_sigma]
  calc
    _ = ∑ _z ∈ cell A T 0,(cell A T 0).card.choose 2 := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [symmetric,Finset.card_erase_of_mem hz]
      have pos := Finset.card_pos.mpr ⟨z,hz⟩
      rw [show (cell A T 0).card-1+1=(cell A T 0).card by omega]
    _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul]

theorem zero_high (A : Set Nat) (T j : Nat) (jp : 0<j) :
    (records A T 0 j).card = (cell A T 0).card*((cell A T j).card*((cell A T j).card-1)) := by
  rw [records,Nat.zero_add,Finset.card_sigma]
  calc
    _ = ∑ _z ∈ cell A T j,(cell A T 0).card*((cell A T j).card-1) := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [erased_elsewhere (ne_of_lt jp) hz,
        ascending _ _ (fun x hx y hy => (before jp hx (Finset.mem_erase.mp hy).2).le),
        Finset.card_erase_of_mem hz]
    _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul]; ring

theorem positive_equal (A : Set Nat) (T i : Nat) (ip : 0<i) :
    (records A T i i).card=((cell A T i).card+1).choose 2*(cell A T (i+i)).card := by
  rw [records,Finset.card_sigma]
  calc
    _ = ∑ _z ∈ cell A T (i+i),((cell A T i).card+1).choose 2 := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [erased_elsewhere (show i≠i+i by omega) hz,symmetric]
    _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]

theorem positive_ordered (A : Set Nat) (T i j : Nat) (ip : 0<i) (ij : i<j) :
    (records A T i j).card=(cell A T i).card*((cell A T j).card*(cell A T (i+j)).card) := by
  rw [records,Finset.card_sigma]
  calc
    _ = ∑ _z ∈ cell A T (i+j),(cell A T i).card*(cell A T j).card := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [erased_elsewhere (show i≠i+j by omega) hz,
        erased_elsewhere (show j≠i+j by omega) hz,
        ascending _ _ (fun x hx y hy => (before ij hx hy).le)]
    _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul]; ring

def cost (n : Nat → Nat) (i j : Nat) : Nat :=
  if i=0 then
    if j=0 then n 0*(n 0).choose 2 else n 0*(n j*(n j-1))
  else
    if i=j then (n i+1).choose 2*n (i+j) else n i*(n j*n (i+j))

theorem formula (A : Set Nat) (T i j : Nat) (order : i≤j) :
    (records A T i j).card=cost (fun k => (cell A T k).card) i j := by
  by_cases low : i=0
  · subst i
    by_cases zero : j=0
    · subst j
      simpa only [cost,if_pos rfl] using zero_zero A T
    · simpa only [cost,if_pos rfl,if_neg zero] using zero_high A T j (by omega)
  · by_cases tie : i=j
    · subst j
      simpa only [cost,if_neg low,if_pos rfl] using positive_equal A T i (by omega)
    · simpa only [cost,if_neg low,if_neg tie] using positive_ordered A T i j (by omega) (by omega)

end Erdos41.FullSchurCellCounts
#print axioms Erdos41.FullSchurCellCounts.zero_zero
#print axioms Erdos41.FullSchurCellCounts.zero_high
#print axioms Erdos41.FullSchurCellCounts.positive_equal
#print axioms Erdos41.FullSchurCellCounts.positive_ordered
#print axioms Erdos41.FullSchurCellCounts.formula
