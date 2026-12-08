import lemmas.FiveColumnHeight

namespace SquareAdditiveSearch.Mixed

/-- An explicitly factored odd prime power. A zero exponent permits an absent
odd factor without changing the denominator. -/
structure OddPrimePower where
  p : Nat
  k : Nat
  prime : 1<p ∧ ∀ d : Nat, d∣p → d=1 ∨ d=p
  odd : p%2=1

def OddPrimePower.value (P : OddPrimePower) := P.p^P.k

private theorem oddSign (P : OddPrimePower) {q u v : Nat} (unit : P.p.Coprime u)
    (div : P.value∣q) (eqn : v^2%q^2=u^2%q^2) :
    ((P.value^2:Nat):Int)∣(v:Int)-u ∨ ((P.value^2:Nat):Int)∣(v:Int)+u := by
  have e : P.value^2=P.p^(2*P.k) := by
    unfold OddPrimePower.value
    rw [← Nat.pow_mul,Nat.mul_comm P.k 2]
  rw [e]
  exact oddSquareSigns P.prime P.odd unit div eqn

private theorem twoCo (P : OddPrimePower) : Nat.Coprime 2 P.p := by
  change Nat.gcd 2 P.p=1
  rw [Nat.gcd_rec,P.odd]
  decide

private theorem pairCo (P R : OddPrimePower) (co : P.p.Coprime R.p) :
    (P.value^2).Coprime (R.value^2) :=
  (((co.pow_left P.k).pow_right R.k).pow_left 2).pow_right 2

private theorem twoBlockCo (P : OddPrimePower) (a : Nat) :
    (2^a).Coprime (P.value^2) := ((((twoCo P).pow_left a).pow_right P.k).pow_right 2)

/-- Five increasing cleared roots, with an odd anchor, share their squares'
residue modulo q². D and F are gaps from the largest column to two lower ones. -/
structure Grid (q E : Nat) where
  x : Fin 5 → Nat
  increasing : ∀ i j, i<j → x i<x j
  anchorOdd : x 0%2=1
  common : ∀ i, (x i)^2%q^2=(x 0)^2%q^2
  D : Nat
  F : Nat
  positiveD : 0<D
  positiveF : 0<F
  spanD : D≤E
  spanF : F≤E
  gapD : (x 4)^2=(x 0)^2+D*q^2
  gapF : (x 4)^2=(x 1)^2+F*q^2

/-- Build all modular and gap data from the ordinary five column equations. -/
def Grid.ofOffsets {q : Nat} (hq : 0<q) (offset root : Fin 5 → Nat)
    (asc : ∀ i j, i<j → offset i<offset j) (zero : offset 0=0)
    (odd : root 0%2=1) (grid : ∀ i, (root i)^2=(root 0)^2+offset i*q^2) :
    Grid q (offset 4) := by
  have h04 := asc 0 4 (by decide)
  have h14 := asc 1 4 (by decide)
  refine ⟨root,?_,odd,?_,offset 4,offset 4-offset 1,by omega,by omega,
    Nat.le_refl _,Nat.sub_le _ _,grid 4,?_⟩
  · intro i j ij
    apply Decidable.byContradiction
    intro neg
    have squares := Nat.mul_self_le_mul_self (show root j≤root i by omega)
    have delta := Nat.mul_lt_mul_of_pos_right (asc i j ij) (Nat.pow_pos hq (n:=2))
    have one := grid i
    have two := grid j
    simp only [Nat.pow_two] at one two squares delta
    omega
  · intro i
    rw [grid i]
    simp [Nat.add_mod]
  · have eq : offset 4=offset 1+(offset 4-offset 1) := by omega
    have top := grid 4
    have next := grid 1
    rw [eq,Nat.add_mul] at top
    omega

/-- Two odd prime-power factors may accompany an arbitrary positive power of
two. All sign hypotheses follow from the stated square residues and units. -/
theorem evenTwoOddFactors {q E a : Nat} (ha : 0<a) (P R : OddPrimePower)
    (factor : q=2^a*P.value*R.value) (g : Grid q E)
    (co : P.p.Coprime R.p) (up : P.p.Coprime (g.x 0)) (ur : R.p.Coprime (g.x 0)) :
    q^2≤(4*E)^3 := by
  have d2 : 2^a∣q := ⟨_,by rw [factor,Nat.mul_assoc]⟩
  have dp : P.value∣q := ⟨2^a*R.value,by rw [factor]; ac_rfl⟩
  have dr : R.value∣q := ⟨2^a*P.value,by rw [factor]; ac_rfl⟩
  have hq : 0<q := by
    rw [factor]
    exact Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by have := P.prime.1; omega))) (Nat.pow_pos (by have := R.prime.1; omega))
  let A := 2^(2*a-1)
  have ap := twoBlockCo P (2*a-1)
  have ar := twoBlockCo R (2*a-1)
  have pr := pairCo P R co
  have pair : [A,P.value^2,R.value^2,1].Pairwise Nat.Coprime := by
    simp [List.pairwise_cons,A]
    exact ⟨⟨ap,ar⟩,pr⟩
  have twoSq : (2^a)^2=2*A := by
    rw [← Nat.pow_mul,Nat.mul_comm a 2]
    calc
      2^(2*a)=2^((2*a-1)+1) := by congr 1 <;> omega
      _ = _ := by rw [Nat.pow_succ,Nat.mul_comm]
  have size : q^2=2*[A,P.value^2,R.value^2,1].prod := by
    rw [factor,Nat.mul_pow,Nat.mul_pow,twoSq]
    simp only [List.prod_cons,List.prod_nil,Nat.mul_one]
    ac_rfl
  exact five_column_denominator_height g.x g.increasing hq pair (Nat.le_of_eq size)
    (fun i => evenSquareSigns ha g.anchorOdd d2 (g.common i))
    (fun i => oddSign P up dp (g.common i)) (fun i => oddSign R ur dr (g.common i))
    (fun _ _ => by simp) g.positiveD g.positiveF g.spanD g.spanF g.gapD g.gapF

/-- A single factor of two can accompany three odd prime powers, since both
signs agree modulo two for odd roots. -/
theorem twiceThreeOddFactors {q E : Nat} (P R S : OddPrimePower)
    (factor : q=2*P.value*R.value*S.value) (g : Grid q E)
    (pr : P.p.Coprime R.p) (ps : P.p.Coprime S.p) (rs : R.p.Coprime S.p)
    (up : P.p.Coprime (g.x 0)) (ur : R.p.Coprime (g.x 0)) (us : S.p.Coprime (g.x 0)) :
    q^2≤(4*E)^3 := by
  have dp : P.value∣q := ⟨2*R.value*S.value,by rw [factor]; ac_rfl⟩
  have dr : R.value∣q := ⟨2*P.value*S.value,by rw [factor]; ac_rfl⟩
  have ds : S.value∣q := ⟨2*P.value*R.value,by rw [factor]; ac_rfl⟩
  have d2 : 2^1∣q := ⟨P.value*R.value*S.value,by rw [factor,Nat.pow_one]; ac_rfl⟩
  have pos (T : OddPrimePower) : 0<T.value := Nat.pow_pos (by have := T.prime.1; omega)
  have hq : 0<q := by rw [factor]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pos P)) (pos R)) (pos S)
  have co2 (T : OddPrimePower) : (T.value^2).Coprime 2 := (((twoCo T).symm.pow_left T.k).pow_left 2)
  have pair : [P.value^2,R.value^2,S.value^2,2].Pairwise Nat.Coprime := by
    simp [List.pairwise_cons]
    exact ⟨⟨pairCo P R pr,pairCo P S ps,co2 P⟩,⟨pairCo R S rs,co2 R⟩,co2 S⟩
  have size : q^2=2*[P.value^2,R.value^2,S.value^2,2].prod := by
    rw [factor,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow]
    simp only [List.prod_cons,List.prod_nil,Nat.mul_one]
    change (2*2 * P.value^2 * R.value^2 * S.value^2) = _
    ac_rfl
  have odd (i : Fin 5) : g.x i%2=1 := by
    have sign := evenSquareSigns (a:=1) (by decide) g.anchorOdd d2 (g.common i)
    change (2:Int)∣(g.x i:Int)-g.x 0 ∨ (2:Int)∣(g.x i:Int)+g.x 0 at sign
    have := g.anchorOdd
    rcases sign with ⟨t,ht⟩ | ⟨t,ht⟩ <;> omega
  have both (i j : Fin 5) : (2:Int)∣(g.x i:Int)-g.x j ∧ (2:Int)∣(g.x i:Int)+g.x j := by
    have := odd i
    have := odd j
    constructor <;> omega
  exact five_column_denominator_height g.x g.increasing hq pair (Nat.le_of_eq size)
    (fun i => oddSign P up dp (g.common i)) (fun i => oddSign R ur dr (g.common i))
    (fun i => oddSign S us ds (g.common i)) both g.positiveD g.positiveF g.spanD g.spanF g.gapD g.gapF

#print axioms evenTwoOddFactors
#print axioms twiceThreeOddFactors

end SquareAdditiveSearch.Mixed
