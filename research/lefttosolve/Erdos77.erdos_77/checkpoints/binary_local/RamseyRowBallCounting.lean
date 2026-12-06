import RamseyRowBallArithmetic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators

namespace Erdos77RowBalls

noncomputable def bit (p : Prop) : ℕ:=by
  classical
  exact if p then 1 else 0

/-- Count indicator bits using the requested decidable predicate, even
when the classical decision procedure used by bit is a different instance. -/
theorem sum_bit_card {X : Type*} (s : Finset X) (p : X → Prop) [DecidablePred p] :
    (∑x∈s,bit (p x))=(s.filter p).card := by
  calc
    _ = ∑x∈s,if p x then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : p x <;> simp [bit,h]
    _ = _ := (Finset.card_filter p s).symm

def total {U V : Type*} [Fintype U] [Fintype V] (c : U→V→ℕ) : ℕ:=∑x,∑y,c x y

private theorem total_one (U V : Type*) [Fintype U] [Fintype V] :
    total (fun _ : U=>fun _ : V=>1)=Fintype.card U*Fintype.card V:=by simp [total]

private theorem total_diag (U : Type*) [Fintype U] : total (fun x y : U=>bit (x=y))=Fintype.card U:=by
  classical
  simp [total,bit]

private theorem total_adj {U : Type*} [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj] :
    total (fun x y=>bit (G.Adj x y))=2*G.edgeFinset.card:=by
  classical
  calc
    _ = ∑x : U,G.degree x:=by
      apply Finset.sum_congr rfl
      intro x _
      rw [←G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter]
      exact sum_bit_card Finset.univ (G.Adj x)
    _ = _:=G.sum_degrees_eq_twice_card_edges

private theorem diagonal_balance {U : Type*} [Fintype U] (G : SimpleGraph U) [DecidableRel G.Adj]
    (c : U→U→ℕ) (eqn : ∀x y,c x y+bit (G.Adj x y)+bit (x=y)=1) :
    total c+2*G.edgeFinset.card+Fintype.card U=Fintype.card U*Fintype.card U:=by
  calc
    _ = total (fun x y=>c x y+bit (G.Adj x y)+bit (x=y)):=by
      rw [←total_adj G,←total_diag U]
      simp only [total,Finset.sum_add_distrib]
    _ = total (fun _ : U=>fun _ : U=>1):=congrArg total (funext fun x=>funext fun y=>eqn x y)
    _ = _:=total_one U U

private theorem cross_balance {U V : Type*} [Fintype U] [Fintype V]
    (c : U→V→ℕ) (d : V→U→ℕ) (eqn : ∀x y,c x y+d y x=1) :
    total c+total d=Fintype.card U*Fintype.card V:=by
  have swap : total d=total (fun x y=>d y x):=Finset.sum_comm
  calc
    _ = total (fun x y=>c x y+d y x):=by
      rw [swap]
      simp only [total,Finset.sum_add_distrib]
    _ = total (fun _ : U=>fun _ : V=>1):=congrArg total (funext fun x=>funext fun y=>eqn x y)
    _ = _:=total_one U V

/-- Exact count combining two internal graphs and a cross pair that charges
exactly one endpoint. The row cost can be restricted to these two classes. -/
theorem disagreement_budget {U V : Type*} [Fintype U] [Fintype V]
    (G : SimpleGraph U) (H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (c : (U⊕V)→(U⊕V)→ℕ) {D : ℕ} (radius : ∀i, (∑j,c i j)≤D)
    (red : ∀x y,c (.inl x) (.inl y)+bit (G.Adj x y)+bit (x=y)=1)
    (blue : ∀x y,c (.inr x) (.inr y)+bit (H.Adj x y)+bit (x=y)=1)
    (cross : ∀x y,c (.inl x) (.inr y)+c (.inr y) (.inl x)=1) :
    let u:=Fintype.card U
    let v:=Fintype.card V
    u^2+v^2+u*v≤2*G.edgeFinset.card+2*H.edgeFinset.card+(D+1)*(u+v):=by
  classical
  let rr:=fun x y : U=>c (.inl x) (.inl y)
  let bb:=fun x y : V=>c (.inr x) (.inr y)
  let rb:=fun (x : U) (y : V)=>c (.inl x) (.inr y)
  let br:=fun (y : V) (x : U)=>c (.inr y) (.inl x)
  have g:=diagonal_balance G rr red
  have h:=diagonal_balance H bb blue
  have z:=cross_balance rb br cross
  have cap : total rr+total rb+(total br+total bb)≤(Fintype.card U+Fintype.card V)*D:=by
    calc
      _ = total c:=by
        simp only [total,rr,rb,br,bb,Fintype.sum_sum_type,Finset.sum_add_distrib]
        ac_rfl
      _ ≤ ∑_i : U⊕V,D:=Finset.sum_le_sum (fun i _=>radius i)
      _ = _:=by simp
  dsimp only
  nlinarith only [g,h,z,cap]

/-- A common Turán cap m on the two underlying agreement graphs turns the
exact count into the sharp coefficient m when m≥2. -/
theorem ordered_ball_bound {u v e f m D : ℕ} (m2 : 2≤m)
    (red : u^2+2*m*e≤m*u^2) (blue : v^2+2*m*f≤m*v^2)
    (budget : u^2+v^2+u*v≤2*e+2*f+(D+1)*(u+v)) :
    u+v≤m*(D+1):=by
  have scaled:=Nat.mul_le_mul_left m budget
  have cross:=Nat.mul_le_mul_right (u*v) m2
  have cert : (u+v)*(u+v)≤(m*(D+1))*(u+v):=by nlinarith only [red,blue,scaled,cross]
  by_cases zero:u+v=0
  · omega
  · by_contra! greater
    exact (Nat.not_lt_of_ge cert) (Nat.mul_lt_mul_of_pos_right greater (Nat.pos_of_ne_zero zero))

/-- The two induced Turán bounds and the exact oriented-pair charge inside
the two classes of a single adjacency-profile ball. -/
def ProfileCertificate (u v m D : ℕ) : Prop :=
  ∃ e f : ℕ,u^2+2*m*e≤m*u^2 ∧ v^2+2*m*f≤m*v^2 ∧
    u^2+v^2+u*v≤2*e+2*f+(D+1)*(u+v)

theorem ProfileCertificate.bound {u v m D : ℕ} (h : ProfileCertificate u v m D)
    (large : 2≤m) : u+v≤m*(D+1) := by
  obtain ⟨_,_,red,blue,budget⟩ := h
  exact ordered_ball_bound large red blue budget

/-- The full product term survives before cancelling the volume.
It forces a one-color neighborhood when the sharp bound is reached. -/
theorem ProfileCertificate.balance {u v m D : ℕ} (h : ProfileCertificate u v m D) :
    (u+v)^2+m*(u*v)≤m*(D+1)*(u+v)+2*(u*v) := by
  obtain ⟨_,_,red,blue,budget⟩ := h
  have scaled := Nat.mul_le_mul_left m budget
  nlinarith only [red,blue,scaled]

theorem ProfileCertificate.pure_of_tight {u v m D : ℕ} (h : ProfileCertificate u v m D)
    (large : 2<m) (tight : u+v=m*(D+1)) : u=0 ∨ v=0 := by
  by_contra! both
  have pos : 0<u*v := Nat.mul_pos (Nat.pos_of_ne_zero both.1) (Nat.pos_of_ne_zero both.2)
  have strict := Nat.mul_lt_mul_of_pos_right large pos
  have cert := h.balance
  rw [←tight] at cert
  nlinarith only [cert,strict]

end Erdos77RowBalls

#print axioms Erdos77RowBalls.disagreement_budget
#print axioms Erdos77RowBalls.ordered_ball_bound

#print axioms Erdos77RowBalls.ProfileCertificate.bound
#print axioms Erdos77RowBalls.ProfileCertificate.balance
#print axioms Erdos77RowBalls.ProfileCertificate.pure_of_tight
