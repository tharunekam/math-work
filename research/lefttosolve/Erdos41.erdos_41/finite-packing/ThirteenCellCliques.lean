module
prelude
public import Init
public import Init.Data.List.Pairwise

@[expose] public section
namespace Erdos41.ThirteenCellCliques

def Edge (a : Nat → Nat) (x y : Nat) := x<y ∧ (y-x)^3<a y-a x

def Spread (a : Nat → Nat) := ∀b d,0<d → d^3<4*(a (b+d)-a b)

theorem large_cell (a : Nat → Nat) (s h : Nat)
    (span : (11*h)^3<4*(a (s+11*h)-a s)) :
    ∃j,j<11 ∧ (3*h)^3<a (s+(j+1)*h)-a (s+j*h) := by
  apply Classical.byContradiction
  intro no
  have step (j : Nat) (hj : j<11) :
      a (s+(j+1)*h)≤a (s+j*h)+(3*h)^3 := by
    have small : ¬ (3*h)^3<a (s+(j+1)*h)-a (s+j*h) := fun big => no ⟨j,hj,big⟩
    omega
  have walk (j : Nat) (hj : j≤11) : a (s+j*h)≤a s+j*(3*h)^3 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prev := ih (by omega)
      have next := step j (by omega)
      rw [Nat.succ_mul j ((3*h)^3)]
      omega
  have endBound := walk 11 (Nat.le_refl 11)
  have total : a (s+11*h)-a s≤11*(3*h)^3 := by omega
  have bad := Nat.lt_of_lt_of_le span (Nat.mul_le_mul_left 4 total)
  rw [Nat.mul_pow,Nat.mul_pow] at bad
  change 1331*h^3<4*(11*(27*h^3)) at bad
  omega

theorem split (a : Nat → Nat) (mono : ∀i j,i≤j → a i≤a j) (spread : Spread a)
    (b h : Nat) (hp : 0<h) :
    ∃l r,b≤l ∧ l+h<r ∧ r+h≤b+13*h ∧
      ∀x y,l≤x → x≤l+h → r≤y → y≤r+h → Edge a x y := by
  have span := spread (b+h) (11*h) (Nat.mul_pos (by decide) hp)
  obtain ⟨j,hj,strong⟩ := large_cell a (b+h) h span
  rw [Nat.add_mul,Nat.one_mul] at strong
  have upper := Nat.mul_le_mul_right h (show j≤10 by omega)
  refine ⟨b+j*h,b+h+(j*h+h),by omega,by omega,by omega,?_⟩
  intro x y lx xh ry yh
  have lo := mono x (b+h+j*h) (by omega)
  have hi := mono (b+h+(j*h+h)) y ry
  have dist : y-x≤3*h := by omega
  have power := Nat.pow_le_pow_left dist 3
  exact ⟨by omega,by omega⟩

/-- The interval [b,b+13^k] contains 2^k ordered ranks with the
strict forward cubic increment property on every pair. -/
theorem clique (a : Nat → Nat) (mono : ∀i j,i≤j → a i≤a j) (spread : Spread a)
    (k b : Nat) : ∃xs : List Nat,xs.length=2^k ∧
      (∀x∈xs,b≤x ∧ x≤b+13^k) ∧ xs.Pairwise (Edge a) := by
  induction k generalizing b with
  | zero =>
    refine ⟨[b],rfl,?_,by simp⟩
    intro x hx
    have eq := List.mem_singleton.mp hx
    subst x
    exact ⟨Nat.le_refl _,Nat.le_add_right _ _⟩
  | succ k ih =>
    let h := 13^k
    have hp : 0<h := Nat.pow_pos (by decide)
    obtain ⟨l,r,bl,lr,rb,edges⟩ := split a mono spread b h hp
    obtain ⟨xs,nx,sx,px⟩ := ih l
    obtain ⟨ys,ny,sy,py⟩ := ih r
    have parent : 13^(k+1)=13*h := by rw [Nat.pow_succ,Nat.mul_comm (13^k) 13]
    refine ⟨xs++ys,?_,?_,?_⟩
    · rw [List.length_append,nx,ny,Nat.pow_succ,Nat.mul_two]
    · intro x hx
      rw [parent]
      rcases List.mem_append.mp hx with hx | hy
      · have e : l≤x ∧ x≤l+h := sx x hx
        omega
      · have e : r≤x ∧ x≤r+h := sy x hy
        omega
    · exact List.pairwise_append.mpr ⟨px,py,fun x hx y hy =>
        edges x y (sx x hx).1 (sx x hx).2 (sy y hy).1 (sy y hy).2⟩

end Erdos41.ThirteenCellCliques
#print axioms Erdos41.ThirteenCellCliques.large_cell
#print axioms Erdos41.ThirteenCellCliques.split
#print axioms Erdos41.ThirteenCellCliques.clique
