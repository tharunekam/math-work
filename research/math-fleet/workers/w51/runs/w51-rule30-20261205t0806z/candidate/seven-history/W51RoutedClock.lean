import W51ReturningFork

/-! A common periodic routing policy gives a linear bound on the binary
coding stride when every reachable endpoint can return to the source in
fewer than n steps. In particular a clocked routing family with H+p≤2n
gives stride <6n. The next module constructs the routing family from
bounded strong connectivity. -/
namespace W51.RoutedClock
open W51.FiniteGateGraph

theorem clock_or_signals {n H p : Nat} (positive : 0<p) (E : Nat → Nat → Prop)
    (read : Nat → Bool) (route : Fin n → Nat → Nat)
    (start : ∀ a, route a 0=a.val) (stay : ∀ a t, route a t<n)
    (moves : ∀ a t, E (route a t) (route a (t+1)))
    (clock : ∀ a t, H≤t → read (route a (t+p))=read (route a t))
    (back : ∀ a b, a<n → b<n → ∃ d, d<n ∧ Nonempty (Walk E a b d))
    (x : Nat → Nat) (bounded : ∀ i, x i<n) (actual : ∀ i, E (x i) (x (i+1))) :
    (∀ t, H≤t → read (x (t+p))=read (x t)) ∨
    ∃ v L k, L<2*(H+p+n) ∧ k≤H+p ∧ k<L ∧ ∀ bits : Nat → Bool,
      ∃ y : Nat → Nat, y 0=v ∧ (∀ t, E (y t) (y (t+1))) ∧
        ∀ j, read (y (j*L+k))=bits j := by
  classical
  by_cases fork : ∃ a b : Fin n, ∃ j, E a.val b.val ∧ j<H+p ∧
      read (route a (j+1))≠read (route b j)
  · right
    obtain ⟨a,b,j,ab,hj,diff⟩ := fork
    let u : Walk E a.val (route a (j+1)) (j+1) := {
      vertex := route a, first := start a, last := rfl, step := fun i _ => moves a i }
    let one : Walk E a.val b.val 1 := {
      vertex := fun i => if i=0 then a.val else b.val
      first := rfl
      last := rfl
      step := fun i hi => by
        have zero : i=0 := by omega
        subst i
        exact ab }
    let rest : Walk E b.val (route b j) j := {
      vertex := route b, first := start b, last := rfl, step := fun i _ => moves b i }
    let joined := append one rest
    let w : Walk E a.val (route b j) (j+1) := {
      vertex := joined.vertex
      first := joined.first
      last := (congrArg joined.vertex (Nat.add_comm j 1)).trans joined.last
      step := fun i hi => joined.step i (by omega) }
    obtain ⟨d,hd,⟨ret⟩⟩ := back _ _ (stay a (j+1)) a.isLt
    obtain ⟨e,he,⟨ret'⟩⟩ := back _ _ (stay b j) a.isLt
    refine ⟨a.val,((j+1)+d)+((j+1)+e),j+1,by omega,by omega,by omega,?_⟩
    exact W51.ReturningFork.from_returns u w ret ret' diff
  · left
    have compatible (a b : Fin n) (ab : E a.val b.val) (j : Nat) :
        read (route a (j+1))=read (route b j) := by
      induction j using Nat.strongRecOn with
      | ind j ih =>
        by_cases small : j<H+p
        · exact Classical.byContradiction (fun ne => fork ⟨a,b,j,ab,small,ne⟩)
        · let k := j-p
          have lo : H≤k := by dsimp only [k]; omega
          have eq : k+p=j := by dsimp only [k]; omega
          calc
            read (route a (j+1)) = read (route a ((k+1)+p)) := by rw [show (k+1)+p=j+1 by omega]
            _ = read (route a (k+1)) := clock a (k+1) (by omega)
            _ = read (route b k) := ih k (by omega)
            _ = read (route b (k+p)) := (clock b k lo).symm
            _ = read (route b j) := by rw [eq]
    let atState (i : Nat) : Fin n := ⟨x i,bounded i⟩
    have align (i j : Nat) : read (route (atState i) j)=read (x (i+j)) := by
      induction j generalizing i with
      | zero => rw [start,Nat.add_zero]
      | succ j ih =>
        have first := compatible (atState i) (atState (i+1)) (actual i) j
        calc
          read (route (atState i) (j+1)) = read (route (atState (i+1)) j) := first
          _ = read (x ((i+1)+j)) := ih (i+1)
          _ = read (x (i+(j+1))) := by rw [show (i+1)+j=i+(j+1) by omega]
    intro t late
    have before := align 0 t
    have after := align 0 (t+p)
    simp only [Nat.zero_add] at before after
    exact after.symm.trans ((clock (atState 0) t late).trans before)

#print axioms clock_or_signals
end W51.RoutedClock
