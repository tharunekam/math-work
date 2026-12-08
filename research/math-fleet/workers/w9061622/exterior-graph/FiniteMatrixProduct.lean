module

public import ExteriorFiniteSum

@[expose] public section

namespace Erdos552.ExteriorGraph

abbrev NatMatrix (m n : Nat) := Fin m → Fin n → Nat

def product {m n k : Nat} (A : NatMatrix m n) (B : NatMatrix n k) : NatMatrix m k :=
  fun i j => finiteSum (fun z => A i z * B z j)

def plus {m n : Nat} (A B : NatMatrix m n) : NatMatrix m n := fun i j => A i j+B i j

def transposed {m n : Nat} (A : NatMatrix m n) : NatMatrix n m := fun j i => A i j

def allOnes {m n : Nat} : NatMatrix m n := fun _ _ => 1

def diagonal {n : Nat} (c : Nat) : NatMatrix n n := fun i j => if i=j then c else 0

def Commutes {n : Nat} (A B : NatMatrix n n) : Prop := product A B=product B A

theorem product_assoc {a b c d : Nat} (A : NatMatrix a b) (B : NatMatrix b c) (C : NatMatrix c d) :
    product (product A B) C=product A (product B C) := by
  funext i j
  unfold product
  calc _ = finiteSum (fun z => finiteSum (fun k => A i k*B k z*C z j)) := by
             apply sum_congr
             intro z
             rw [Nat.mul_comm,←sum_scale]
             apply sum_congr
             intro k
             grind only
       _ = finiteSum (fun k => finiteSum (fun z => A i k*B k z*C z j)) := sum_swap _
       _ = _ := by
             apply sum_congr
             intro k
             rw [←sum_scale]
             apply sum_congr
             intro z
             exact Nat.mul_assoc _ _ _

theorem product_plus {a b c : Nat} (A : NatMatrix a b) (B C : NatMatrix b c) :
    product A (plus B C) = plus (product A B) (product A C) := by
  funext i j
  unfold plus product
  rw [←sum_add]
  exact sum_congr (fun z => Nat.mul_add _ _ _)

theorem plus_product {a b c : Nat} (A B : NatMatrix a b) (C : NatMatrix b c) :
    product (plus A B) C = plus (product A C) (product B C) := by
  funext i j
  unfold plus product
  rw [←sum_add]
  exact sum_congr (fun z => Nat.add_mul _ _ _)

theorem transpose_product {a b c : Nat} (A : NatMatrix a b) (B : NatMatrix b c) :
    transposed (product A B) = product (transposed B) (transposed A) := by
  funext j i
  exact sum_congr (fun z => Nat.mul_comm _ _)

theorem commute_square {n : Nat} (A B : NatMatrix n n) (h : Commutes A B) :
    Commutes A (product B B) := by
  change product A B=product B A at h
  unfold Commutes
  calc product A (product B B) = product (product A B) B := (product_assoc _ _ _).symm
       _ = product (product B A) B := by rw [h]
       _ = product B (product A B) := product_assoc _ _ _
       _ = product B (product B A) := by rw [h]
       _ = product (product B B) A := (product_assoc _ _ _).symm

theorem commute_last {n : Nat} (X P Q R J I : NatMatrix n n)
    (relation : plus (plus P Q) R=plus J I)
    (cp : Commutes X P) (cq : Commutes X Q) (cj : Commutes X J) (ci : Commutes X I) :
    Commutes X R := by
  unfold Commutes at *
  have total : product X (plus J I) = product (plus J I) X := by
    rw [product_plus,plus_product,cj,ci]
  rw [←relation,product_plus,product_plus,plus_product,plus_product,cp,cq] at total
  funext a b
  have entry := congrFun (congrFun total a) b
  unfold plus at entry
  omega

theorem commute_ones {n D : Nat} (A : NatMatrix n n) (symm : ∀ i j, A i j=A j i)
    (row : ∀ i, finiteSum (A i)=D) : Commutes A allOnes := by
  funext i j
  unfold product allOnes
  simp only [Nat.mul_one,Nat.one_mul]
  calc finiteSum (A i) = D := row _
       _ = finiteSum (A j) := (row _).symm
       _ = _ := sum_congr (fun k => symm j k)

private theorem sum_weighted_delta {n : Nat} (i : Fin n) (d : Nat) :
    finiteSum (fun k => if k=i then d else 0)=d := by
  calc _ = finiteSum (fun k => d*(if k=i then 1 else 0)) := by
             apply sum_congr
             intro k
             split <;> simp_all
       _ = _ := by rw [sum_scale,sum_delta,Nat.mul_one]

theorem commute_diagonal {n : Nat} (A : NatMatrix n n) (d : Nat) : Commutes A (diagonal d) := by
  funext i j
  unfold product diagonal
  calc _ = finiteSum (fun k => if k=j then A i j*d else 0) := by
             apply sum_congr
             intro k
             by_cases h : k=j <;> simp [h]
       _ = A i j*d := sum_weighted_delta _ _
       _ = finiteSum (fun k => if k=i then A i j*d else 0) := (sum_weighted_delta _ _).symm
       _ = _ := by
             apply sum_congr
             intro k
             by_cases h : k=i
             · subst k; simp [Nat.mul_comm]
             · simp [h,Ne.symm h]

end Erdos552.ExteriorGraph
