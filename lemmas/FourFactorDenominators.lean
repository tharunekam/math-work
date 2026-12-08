import lemmas.FourBlockProducts
import lemmas.ThreeOddBlocksHeight

namespace SquareAdditiveSearch.FourFactors

/-- For distinct grid entries, at least one pair of cleared roots or one pair of
disjoint cleared products has a signed multiple of the global modulus. -/
def Collision (M : Nat) (x : Fin 5 → Nat) : Prop :=
  (∃ i j, i<j ∧ ((M:Int)∣(x i:Int)-x j ∨ (M:Int)∣(x i:Int)+x j)) ∨
  (∃ i j k l, i<j ∧ k<l ∧ Apart i j k l ∧
    ((M:Int)∣(x i:Int)*x j-(x k:Int)*x l ∨ (M:Int)∣(x i:Int)*x j+(x k:Int)*x l))

private theorem powSign (P : OddPower) {q u v : Nat} (unit : P.p.Coprime u)
    (div : P.value∣q) (eqn : v^2%q^2=u^2%q^2) :
    ((P.value^2:Nat):Int)∣(v:Int)-u ∨ ((P.value^2:Nat):Int)∣(v:Int)+u := by
  have e : P.value^2=P.p^(2*P.k) := by unfold OddPower.value; rw [← Nat.pow_mul,Nat.mul_comm P.k 2]
  rw [e]
  exact oddSquareSigns P.prime P.odd unit div eqn

private theorem twoCo (P : OddPower) : Nat.Coprime 2 P.value := by
  apply Nat.Coprime.pow_right P.k
  change Nat.gcd 2 P.p=1
  rw [Nat.gcd_rec,P.odd]
  decide

private theorem squarePairwise (xs : List Nat) (co : xs.Pairwise Nat.Coprime) :
    (xs.map (fun t => t^2)).Pairwise Nat.Coprime := by
  apply List.pairwise_map.mpr
  exact co.imp (fun h => (h.pow_left 2).pow_right 2)

private theorem neutralTail {xs : List Nat} {T : Nat} (co : xs.Pairwise Nat.Coprime)
    (unit : ∀ x∈xs,x.Coprime T) : (xs++[T]).Pairwise Nat.Coprime := by
  apply List.pairwise_append.mpr
  refine ⟨co,by simp,?_⟩
  intro x hx y hy
  have yT : y=T := by simpa using hy
  exact yT ▸ unit x hx

private theorem combine (f : Fin 4 → Nat) (T M : Nat) (x : Fin 5 → Nat)
    (co : [f 0,f 1,f 2,f 3,T].Pairwise Nat.Coprime) (eq : fourModulus f T=M)
    (hs : ∀ i t, (f t:Int)∣(x i:Int)-x 0 ∨ (f t:Int)∣(x i:Int)+x 0)
    (neutral : ∀ i, (T:Int)∣(x i:Int)-x 0 ∧ (T:Int)∣(x i:Int)+x 0) : Collision M x := by
  subst M
  exact four_block_product_dichotomy f T (fun i => (x i:Int)) (x 0) co hs neutral

private theorem withFourOdd (P : Fin 4 → OddPower) {q T : Nat} (x : Fin 5 → Nat)
    (co : [(P 0).value,(P 1).value,(P 2).value,(P 3).value].Pairwise Nat.Coprime)
    (div : ∀ t, (P t).value∣q) (units : ∀ t,(P t).p.Coprime (x 0))
    (common : ∀ i,(x i)^2%q^2=(x 0)^2%q^2) (ct : ∀ t,((P t).value^2).Coprime T)
    (neutral : ∀ i, (T:Int)∣(x i:Int)-x 0 ∧ (T:Int)∣(x i:Int)+x 0) :
    Collision (fourModulus (fun t => (P t).value^2) T) x := by
  let xs := [(P 0).value,(P 1).value,(P 2).value,(P 3).value]
  have mco := squarePairwise xs co
  refine combine (fun t => (P t).value^2) T _ x (neutralTail (T:=T) mco ?_) rfl
    (fun i t => powSign _ (units t) (div t) (common i)) neutral
  intro v hv
  change v ∈ [(P 0).value^2,(P 1).value^2,(P 2).value^2,(P 3).value^2] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl
  · exact ct 0
  · exact ct 1
  · exact ct 2
  · exact ct 3

def fourOddProduct (P : Fin 4 → OddPower) :=
  (P 0).value*(P 1).value*(P 2).value*(P 3).value

private theorem factorDivides (P : Fin 4 → OddPower) (i : Fin 4) : (P i).value ∣ fourOddProduct P := by
  have all : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
  rcases all i with rfl|rfl|rfl|rfl
  · exact ⟨(P 1).value*(P 2).value*(P 3).value,by unfold fourOddProduct; ac_rfl⟩
  · exact ⟨(P 0).value*(P 2).value*(P 3).value,by unfold fourOddProduct; ac_rfl⟩
  · exact ⟨(P 0).value*(P 1).value*(P 3).value,by unfold fourOddProduct; ac_rfl⟩
  · exact ⟨(P 0).value*(P 1).value*(P 2).value,by unfold fourOddProduct; ac_rfl⟩

/-- For four odd prime powers, the complete modulus is q². -/
theorem fourOddCollision (P : Fin 4 → OddPower) {q : Nat} (factor : q=fourOddProduct P)
    (x : Fin 5 → Nat) (co : [(P 0).value,(P 1).value,(P 2).value,(P 3).value].Pairwise Nat.Coprime)
    (unit : ∀ t,(P t).p.Coprime (x 0)) (common : ∀ i,(x i)^2%q^2=(x 0)^2%q^2) :
    Collision (q^2) x := by
  have out := withFourOdd P (T:=1) x co (fun t => factor ▸ factorDivides P t) unit common
    (by intro t; simp) (by intro i; simp)
  have eq : fourModulus (fun t => (P t).value^2) 1=q^2 := by
    simp [fourModulus,factor,fourOddProduct,Nat.mul_pow,Nat.mul_assoc]
  exact eq ▸ out

/-- For twice four odd prime powers, both orientations at 2 hold, yielding q²/2. -/
theorem doubledFourOddCollision (P : Fin 4 → OddPower) {q : Nat} (factor : q=2*fourOddProduct P)
    (x : Fin 5 → Nat) (co : [(P 0).value,(P 1).value,(P 2).value,(P 3).value].Pairwise Nat.Coprime)
    (unit : ∀ t,(P t).p.Coprime (x 0)) (odd : x 0%2=1)
    (common : ∀ i,(x i)^2%q^2=(x 0)^2%q^2) : Collision (q^2/2) x := by
  have d2 : 2^1∣q := ⟨_,by simpa using factor⟩
  have div (t : Fin 4) : (P t).value∣q :=
    Nat.dvd_trans (factorDivides P t) (factor ▸ Nat.dvd_mul_left _ _)
  have both (i : Fin 5) : (2:Int)∣(x i:Int)-x 0 ∧ (2:Int)∣(x i:Int)+x 0 := by
    have h := evenSquareSigns (a:=1) (by decide) odd d2 (common i)
    change (2:Int)∣(x i:Int)-x 0 ∨ (2:Int)∣(x i:Int)+x 0 at h
    rcases h with ⟨n,hn⟩ | ⟨n,hn⟩ <;> constructor <;> omega
  have out := withFourOdd P x co div unit common (fun t => (twoCo (P t)).symm.pow_left 2) both
  have eq : q^2=2*fourModulus (fun t => (P t).value^2) 2 := by
    simp only [factor,fourOddProduct,fourModulus,Nat.mul_pow,List.prod_cons,List.prod_nil,Nat.mul_one]
    change (2*2)*_ = _
    ac_rfl
  rw [eq,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  exact out

/-- For a positive power of two times three odd powers, the even block contributes
2^(2a-1), and the four effective blocks again have product q²/2. -/
theorem evenThreeOddCollision (P R S : OddPower) {q a : Nat} (ha : 0<a)
    (factor : q=2^a*P.value*R.value*S.value) (x : Fin 5 → Nat)
    (co : [P.value,R.value,S.value].Pairwise Nat.Coprime)
    (up : P.p.Coprime (x 0)) (ur : R.p.Coprime (x 0)) (us : S.p.Coprime (x 0))
    (odd : x 0%2=1) (common : ∀ i,(x i)^2%q^2=(x 0)^2%q^2) : Collision (q^2/2) x := by
  let A := 2^(2*a-1)
  let f : Fin 4 → Nat := Fin.cases A (Fin.cases (P.value^2) (Fin.cases (R.value^2) (fun _ => S.value^2)))
  have dp : P.value∣q := ⟨2^a*R.value*S.value,by rw [factor]; ac_rfl⟩
  have dr : R.value∣q := ⟨2^a*P.value*S.value,by rw [factor]; ac_rfl⟩
  have ds : S.value∣q := ⟨2^a*P.value*R.value,by rw [factor]; ac_rfl⟩
  have d2 : 2^a∣q := ⟨P.value*R.value*S.value,by rw [factor]; ac_rfl⟩
  have signed (i : Fin 5) (t : Fin 4) :
      (f t:Int)∣(x i:Int)-x 0 ∨ (f t:Int)∣(x i:Int)+x 0 := by
    have all : ∀ n : Fin 4, n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by decide
    rcases all t with rfl|rfl|rfl|rfl
    · exact evenSquareSigns ha odd d2 (common i)
    · exact powSign P up dp (common i)
    · exact powSign R ur dr (common i)
    · exact powSign S us ds (common i)
  have co' : [A,P.value^2,R.value^2,S.value^2].Pairwise Nat.Coprime := by
    apply List.pairwise_cons.mpr
    refine ⟨?_,squarePairwise _ co⟩
    intro b hb
    have per (T : OddPower) : A.Coprime (T.value^2) := ((twoCo T).pow_left (2*a-1)).pow_right 2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl
    · exact per P
    · exact per R
    · exact per S
  have eq : q^2=2*fourModulus f 1 := by
    have e : (2^a)^2=2*A := by
      rw [←Nat.pow_mul,Nat.mul_comm a 2]
      calc 2^(2*a)=2^((2*a-1)+1) := by congr 1 <;> omega
           _ = _ := by rw [Nat.pow_succ,Nat.mul_comm]
    change q^2=2*[A,P.value^2,R.value^2,S.value^2,1].prod
    rw [factor,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow,e]
    simp only [List.prod_cons,List.prod_nil,Nat.mul_one]
    ac_rfl
  have ext : [f 0,f 1,f 2,f 3,1].Pairwise Nat.Coprime :=
    neutralTail co' (by intro _ _; simp)
  rw [eq,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  exact combine f 1 _ x ext rfl signed (by intro i; simp)

#print axioms fourOddCollision
#print axioms doubledFourOddCollision
#print axioms evenThreeOddCollision

end SquareAdditiveSearch.FourFactors
