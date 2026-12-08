module

public import FiniteMatrixProduct
public import HostCubicBase

@[expose] public section

namespace Erdos552.RawSquareHost

open ExteriorGraph

/-- An ordinary finite simple graph with codegree at most one. -/
structure Graph (n : Nat) where
  edge : Fin n → Fin n → Bool
  symm : ∀ u v, edge u v=edge v u
  loopless : ∀ u, edge u u=false
  square : HostCubic.SquareFree (fun u v => edge u v=true)

variable {n : Nat}

def adjacency (G : Graph n) : NatMatrix n n := fun u v => (G.edge u v).toNat

def degree (G : Graph n) (u : Fin n) := finiteSum (adjacency G u)

def Missing (G : Graph n) (u v : Fin n) : Prop :=
  u≠v ∧ ¬∃ z, G.edge u z=true ∧ G.edge v z=true

noncomputable def leave (G : Graph n) : NatMatrix n n := by
  classical exact fun u v => if Missing G u v then 1 else 0

def degreeDiagonal (G : Graph n) : NatMatrix n n := fun u v => if u=v then degree G u else 0

theorem adj_sym (G : Graph n) (u v : Fin n) : adjacency G u v=adjacency G v u :=
  congrArg Bool.toNat (G.symm u v)

theorem leave_sym (G : Graph n) (u v : Fin n) : leave G u v=leave G v u := by
  classical
  have iff : Missing G u v ↔ Missing G v u := by
    constructor <;> rintro ⟨ne,h⟩ <;> exact ⟨Ne.symm ne,fun ⟨z,a,b⟩ => h ⟨z,b,a⟩⟩
  simp only [leave,iff]

theorem select_sum {k : Nat} (u : Fin k) (h : Nat) :
    finiteSum (fun v => if v=u then h else 0)=h := by
  calc _ = finiteSum (fun v => h*(if v=u then 1 else 0)) := sum_congr (fun v => by split <;> simp_all)
       _ = _ := by rw [sum_scale,sum_delta,Nat.mul_one]

theorem walks_one (G : Graph n) {u v : Fin n} (ne : u≠v)
    (common : ∃ z,G.edge u z=true ∧ G.edge v z=true) : product (adjacency G) (adjacency G) u v=1 := by
  obtain ⟨z,uz,vz⟩ := common
  unfold product
  rw [sum_congr (g:=fun w => if w=z then 1 else 0) (fun w => ?_),sum_delta]
  by_cases e : w=z
  · subst w
    simp [adjacency,uz,G.symm z v,vz]
  · by_cases a : G.edge u w=true
    · have b : G.edge w v=false := Bool.eq_false_iff.mpr (fun h => e (G.square u v w z ne a ((G.symm _ _).trans h) uz vz))
      simp [adjacency,b,e]
    · simp [adjacency,Bool.eq_false_iff.mpr a,e]

private theorem walks_zero (G : Graph n) {u v : Fin n}
    (missing : ¬∃ z,G.edge u z=true ∧ G.edge v z=true) : product (adjacency G) (adjacency G) u v=0 := by
  unfold product
  rw [sum_congr (g:=fun _ => 0) (fun z => ?_),sum_const,Nat.mul_zero]
  by_cases e : G.edge u z=true
  · have b : G.edge z v=false := Bool.eq_false_iff.mpr (fun h => missing ⟨z,e,(G.symm _ _).trans h⟩)
    simp [adjacency,b]
  · simp [adjacency,Bool.eq_false_iff.mpr e]

private theorem walks_self (G : Graph n) (u : Fin n) :
    product (adjacency G) (adjacency G) u u=degree G u := by
  apply sum_congr
  intro z
  rw [adj_sym G z u]
  unfold adjacency
  cases G.edge u z <;> decide

theorem host_square (G : Graph n) :
    plus (plus (product (adjacency G) (adjacency G)) (leave G)) (diagonal 1)=plus allOnes (degreeDiagonal G) := by
  classical
  funext u v
  unfold plus diagonal allOnes degreeDiagonal leave Missing
  by_cases ne : u=v
  · subst v
    simp [walks_self]
    omega
  · by_cases c : ∃ z,G.edge u z=true ∧ G.edge v z=true
    · simp [ne,c,walks_one G ne c]
    · simp [ne,c,walks_zero G c]

private theorem mul_deg (G : Graph n) (A : NatMatrix n n) (u v : Fin n) :
    product A (degreeDiagonal G) u v=A u v*degree G v := by
  unfold product degreeDiagonal
  rw [sum_congr (g:=fun z => if z=v then A u v*degree G v else 0) (fun z => ?_),select_sum]
  by_cases e : z=v <;> simp [e]

private theorem deg_mul (G : Graph n) (A : NatMatrix n n) (u v : Fin n) :
    product (degreeDiagonal G) A u v=degree G u * A u v := by
  unfold product degreeDiagonal
  rw [sum_congr (g:=fun z => if z=u then degree G u * A u v else 0) (fun z => ?_),select_sum]
  by_cases e : z=u <;> simp [e,Ne.symm]

/-- The adjacency-leave commutator keeps the host degrees as actual
vertex functions and does not assume any regularity. -/
theorem host_leave_commutator (G : Graph n) (u v : Fin n) :
    product (adjacency G) (leave G) u v + degree G v + degree G u * adjacency G u v =
      product (leave G) (adjacency G) u v + degree G u + adjacency G u v * degree G v := by
  let A := adjacency G
  have h := host_square G
  have left := congrArg (fun M => product A M) h
  have right := congrArg (fun M => product M A) h
  change product A (plus (plus (product A A) (leave G)) (diagonal 1))=product A (plus allOnes (degreeDiagonal G)) at left
  change product (plus (plus (product A A) (leave G)) (diagonal 1)) A=product (plus allOnes (degreeDiagonal G)) A at right
  rw [product_plus,product_plus,product_plus,←product_assoc] at left
  rw [plus_product,plus_product,plus_product] at right
  have l := congrFun (congrFun left u) v
  have r := congrFun (congrFun right u) v
  have one : product A allOnes u v=degree G u := by simp [product,allOnes,A,degree]
  have two : product allOnes A u v=degree G v := by
    simp only [product,allOnes,Nat.one_mul]
    exact sum_congr (fun z => adj_sym G z v)
  have same := congrFun (congrFun (commute_diagonal A 1) u) v
  unfold plus at l r
  rw [one,mul_deg] at l
  rw [two,deg_mul] at r
  change product A (leave G) u v + degree G v + degree G u*A u v =
    product (leave G) A u v + degree G u + A u v*degree G v
  omega

#print axioms host_leave_commutator

end Erdos552.RawSquareHost
