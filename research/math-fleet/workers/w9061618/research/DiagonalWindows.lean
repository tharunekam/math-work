prelude
import SquareGrid
import Init.Classical

namespace DenseSidon.Sparse

def Bound (D : Nat → Nat) (k N : Nat) : Prop := N^(k-2)≤D N^(2*k)

theorem lower_degree {D : Nat → Nat} {N k d : Nat} (positive : 0<N)
    (hk : 2<k) (kd : k≤d) (hd : Bound D d N) : Bound D k N := by
  have exp : (k-2)*d ≤ (d-2)*k := by
    have ed : d=(d-2)+2 := by omega
    have ek : k=(k-2)+2 := by omega
    calc
      (k-2)*d = (k-2)*(d-2)+(k-2)*2 := by rw [←Nat.mul_add,←ed]
      _ ≤ (d-2)*(k-2)+(d-2)*2 := by rw [Nat.mul_comm (k-2) (d-2)]; omega
      _ = (d-2)*k := by rw [←Nat.mul_add,←ek]
  have raised := Nat.pow_le_pow_left hd k
  change (N^(d-2))^k≤(D N^(2*d))^k at raised
  rw [←Nat.pow_mul,←Nat.pow_mul] at raised
  have rhs : (2*d)*k=(2*k)*d := by rw [Nat.mul_assoc,Nat.mul_comm d k,←Nat.mul_assoc]
  have kth : (N^(k-2))^d≤(D N^(2*k))^d := by
    rw [←Nat.pow_mul,←Nat.pow_mul,←rhs]
    exact Nat.le_trans (Nat.pow_le_pow_right positive exp) raised
  exact Nat.le_of_not_gt fun bad => (Nat.not_lt_of_ge kth) (Nat.pow_lt_pow_left bad (by omega))

private def largest (T : Nat → Nat) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if T (k+1)≤j then k+1 else largest T j k

private theorem largest_spec (T : Nat → Nat) (j n : Nat) :
    largest T j n≤n ∧ (largest T j n=0 ∨ T (largest T j n)≤j) ∧
      ∀ k, k≤n → T k≤j → k≤largest T j n := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,Or.inl rfl,fun _ h _ => h⟩
  | succ n ih =>
    rw [largest]
    split
    next h => exact ⟨Nat.le_refl _,Or.inr h,fun _ h _ => h⟩
    next h =>
      refine ⟨by omega,ih.2.1,?_⟩
      intro k le atK
      apply ih.2.2 _ _ atK
      by_cases e : k=n+1
      · exact False.elim (h (e ▸ atK))
      · omega

def Windows (F : Nat → (Nat → Nat) → Prop) : Prop :=
  ∃ T : Nat → Nat, ∀ m, ∃ D, F m D ∧
    ∀ k N, 2<k → k≤m → T k≤N → N≤m → Bound D k N

/-- The same exponent schedule works on every horizon; each square-grid point
requests just one inequality, and there are no constraints at other cutoffs. -/
def Diagonal (F : Nat → (Nat → Nat) → Prop) : Prop :=
  ∃ d : Nat → Nat, (∀ k, ∃ J, ∀ j, J≤j → k≤d j) ∧
    ∀ m, ∃ D, F m D ∧ ∀ j, grid j≤m → 2<d j → Bound D (d j) (grid j)

private theorem index_le_grid (j : Nat) : j≤grid j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => have := grid_strict j; omega

theorem diagonal_of_windows {F : Nat → (Nat → Nat) → Prop} (windows : Windows F) : Diagonal F := by
  obtain ⟨T,windows⟩ := windows
  let d (j : Nat) := largest T j j
  refine ⟨d,?_,?_⟩
  · intro k
    exact ⟨max k (T k),fun j hj => (largest_spec T j j).2.2 k
      (Nat.le_trans (Nat.le_max_left _ _) hj) (Nat.le_trans (Nat.le_max_right _ _) hj)⟩
  · intro m
    obtain ⟨D,hD,w⟩ := windows m
    refine ⟨D,hD,?_⟩
    intro j jm pos
    have sp := largest_spec T j j
    have idx := index_le_grid j
    have dj : d j≤j := sp.1
    have ok : T (d j)≤j := sp.2.1.elim (fun h => False.elim (by change 2<largest T j j at pos; omega)) id
    exact w _ _ pos (by omega) (by omega) jm

theorem windows_of_diagonal {F : Nat → (Nat → Nat) → Prop}
    (mono : ∀ m D, F m D → ∀ a b, a≤b → D a≤D b) (diagonal : Diagonal F) : Windows F := by
  obtain ⟨d,grows,finite⟩ := diagonal
  let J (k : Nat) := Classical.choose (grows (2*k))
  let s (k : Nat) := max (3*k) (J k)
  refine ⟨fun k => grid (s k),?_⟩
  intro m
  obtain ⟨D,hD,w⟩ := finite m
  refine ⟨D,hD,?_⟩
  intro k N hk _ low hi
  obtain ⟨j,hj,lo,up⟩ := grid_window low
  have space : 3*k≤j := Nat.le_trans (Nat.le_max_left _ _) hj
  have jJ : J k≤j := Nat.le_trans (Nat.le_max_right _ _) hj
  have dlarge := Classical.choose_spec (grows (2*k)) j jJ
  have point := w j (Nat.le_trans lo hi) (by omega)
  have smaller := lower_degree (D:=D) (N:=grid j) (k:=2*k)
    (Nat.pow_pos (by decide : 0<2)) (by omega) dlarge point
  exact interpolate hk space (Nat.le_of_lt up) (mono m D hD _ _ lo) smaller

theorem diagonal_iff_windows (F : Nat → (Nat → Nat) → Prop)
    (mono : ∀ m D, F m D → ∀ a b, a≤b → D a≤D b) :
    Diagonal F ↔ Windows F := ⟨windows_of_diagonal mono,diagonal_of_windows⟩

end DenseSidon.Sparse
#print axioms DenseSidon.Sparse.lower_degree
#print axioms DenseSidon.Sparse.diagonal_iff_windows
