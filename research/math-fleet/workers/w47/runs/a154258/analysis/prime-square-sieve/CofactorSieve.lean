module

prelude
public import Init.Data.Nat.Lemmas
public import Init.Omega
import Init.RCases

@[expose] public section
set_option autoImplicit false
namespace A154258.CofactorSieve

/-- Primality expressed by a universal quantifier over factorizations. -/
def PrimeByFactors (r : Nat) : Prop :=
  1<r ∧ ∀ a b, r=a*b → a=1 ∨ b=1

/-- Keep all primes, including small primes, and all integers with no small
proper divisor. A split a*b with both factors >1 is a proper factorization. -/
def Survives (z r : Nat) : Prop :=
  ∀ a b, r=a*b → 1<a → 1<b → z<a

def SemiprimeAbove (z r : Nat) : Prop :=
  ∃ a b, PrimeByFactors a ∧ PrimeByFactors b ∧ z<a ∧ z<b ∧ r=a*b

theorem split_composite {r : Nat} (hr : 1<r) (h : ¬PrimeByFactors r) :
    ∃ a b, 1<a ∧ 1<b ∧ r=a*b := by
  apply Classical.byContradiction
  intro none
  apply h
  refine ⟨hr,?_⟩
  intro a b eqr
  have a0 : a≠0 := by intro h;rw [h,Nat.zero_mul] at eqr;omega
  have b0 : b≠0 := by intro h;rw [h,Nat.mul_zero] at eqr;omega
  rcases Classical.em (a=1) with ha|ha
  · exact Or.inl ha
  rcases Classical.em (b=1) with hb|hb
  · exact Or.inr hb
  exact False.elim (none ⟨a,b,by omega,by omega,eqr⟩)

theorem prime_survives {r : Nat} (p : PrimeByFactors r) (z : Nat) : Survives z r := by
  intro a b h ha hb
  rcases p.2 a b h with h|h <;> omega

private theorem product_big {a b : Nat} (ha : 1<a) (hb : 1<b) : 1<a*b := by
  have h:=Nat.mul_le_mul (show 2≤a by omega) (show 2≤b by omega)
  omega

private theorem three_large {z r a b c : Nat} (keep : Survives z r)
    (eqr : r=(a*b)*c) (ha : 1<a) (hb : 1<b) (hc : 1<c) : (z+1)^3≤r := by
  have za:=keep a (b*c) (by rw [eqr,Nat.mul_assoc]) ha (product_big hb hc)
  have zb:=keep b (a*c) (by rw [eqr,Nat.mul_comm a b,Nat.mul_assoc]) hb (product_big ha hc)
  have zc:=keep c (a*b) (by rw [eqr,Nat.mul_comm c]) hc (product_big ha hb)
  have h:=Nat.mul_le_mul (Nat.mul_le_mul (show z+1≤a by omega) (show z+1≤b by omega))
    (show z+1≤c by omega)
  rw [eqr,show (z+1)^3=((z+1)*(z+1))*(z+1) by rw [Nat.pow_succ,Nat.pow_two]]
  exact h

theorem classified_survivor {z r : Nat} (hr : 1<r) (small : r<(z+1)^3)
    (keep : Survives z r) : PrimeByFactors r ∨ SemiprimeAbove z r := by
  rcases Classical.em (PrimeByFactors r) with prime|comp
  · exact Or.inl prime
  obtain ⟨a,b,ha,hb,eqr⟩:=split_composite hr comp
  have pa : PrimeByFactors a := by
    apply Classical.byContradiction
    intro nc
    obtain ⟨u,v,hu,hv,eq⟩:=split_composite ha nc
    have large:=three_large keep (by rw [eqr,eq]) hu hv hb
    omega
  have pb : PrimeByFactors b := by
    apply Classical.byContradiction
    intro nc
    obtain ⟨u,v,hu,hv,eq⟩:=split_composite hb nc
    have large:=three_large keep (by rw [eqr,Nat.mul_comm a b,eq]) hu hv ha
    omega
  exact Or.inr ⟨a,b,pa,pb,keep _ _ eqr ha hb,keep _ _ (by rw [eqr,Nat.mul_comm]) hb ha,eqr⟩

theorem prime_excludes_semiprime {z r : Nat} (p : PrimeByFactors r) :
    ¬SemiprimeAbove z r := by
  rintro ⟨a,b,pa,pb,_,_,eqr⟩
  rcases p.2 a b eqr with h|h
  · have ha:=pa.1;omega
  · have hb:=pb.1;omega

#print axioms classified_survivor
#print axioms prime_excludes_semiprime
end A154258.CofactorSieve
