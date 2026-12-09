import E39SingleProductTag
import FormalConjecturesForMathlib.Combinatorics.Basic

namespace DenseSidon.MixedRadix.PrimeReconstruction

/-- At a shared lowest coordinate the active digit is strictly between q
and 2q. Two such digits cannot have the same residue as one active digit. -/
theorem occupied_words_sumfree {q a b c : ℕ}
    (a0 : q<a%(4*q) ∧ a%(4*q)<2*q)
    (b0 : q<b%(4*q) ∧ b%(4*q)<2*q)
    (c0 : q<c%(4*q) ∧ c%(4*q)<2*q) : a+b≠c := by
  intro e
  have rem := congrArg (fun n => n%(4*q)) e
  have small : a%(4*q)+b%(4*q)<4*q := by omega
  rw [Nat.add_mod,Nat.mod_eq_of_lt small] at rem
  omega

private theorem high_part {R u v s t : ℕ} (rp : 0<R) (ls : s<R) (lt : t<R)
    (eq : R*u+s=R*v+t) : u=v := by
  have r := congrArg (fun n => n%R) eq
  simp only [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt ls,Nat.mod_eq_of_lt lt] at r
  exact Nat.eq_of_mul_eq_mul_left rp (by omega)

/-- A dense old prefix can be kept in its original positions when a tagged
Sidon block is attached above it. Injectivity and sum-freeness of the
unscaled new words prevent mixed collisions between the two blocks. -/
theorem graft_prefix {B : ℕ} (bp : 0<B) (A S : Set ℕ) (word digit : ℕ → ℕ)
    (old : IsSidon A) (oldBound : ∀ a∈A,a<B) (range : ∀ p∈S,digit p<B)
    (positive : ∀ p∈S,0<word p) (inj : Set.InjOn word S)
    (free : ∀ p∈S,∀ q∈S,∀ r∈S,word p+word q≠word r)
    (new : IsSidon (productWord B digit word '' S)) :
    IsSidon (A ∪ productWord B digit word '' S) := by
  let f := productWord B digit word
  change IsSidon (A ∪ f '' S)
  have inNew (p : ℕ) (hp : p∈S) : f p∈f '' S := ⟨p,hp,rfl⟩
  have fresh : IsSidon (f '' S) := new
  have above (p : ℕ) (hp : p∈S) : 2*B≤f p := by
    have e := Nat.mul_le_mul_left (2*B) (show 1≤word p from positive p hp)
    rw [Nat.mul_one] at e
    unfold f productWord
    omega
  have mixed (a b p q : ℕ) (ha : a∈A) (hb : b∈A) (hp : p∈S) (hq : q∈S)
      (eq : a+f p=b+f q) : a=b ∧ f p=f q := by
    have a0:=oldBound a ha
    have b0:=oldBound b hb
    have p0:=range p hp
    have q0:=range q hq
    have form (z t : ℕ) : z+f t=(2*B)*word t+(z+digit t) := by unfold f productWord; ring
    rw [form a p,form b q] at eq
    have same := high_part (by omega : 0<2*B) (by omega : a+digit p<2*B)
      (by omega : b+digit q<2*B) eq
    have ident : p=q := inj hp hq same
    subst q
    exact ⟨by omega,rfl⟩
  have three (p q r a : ℕ) (hp : p∈S) (hq : q∈S) (hr : r∈S) (ha : a∈A)
      (eq : f p+f q=a+f r) : False := by
    have p0:=range p hp
    have q0:=range q hq
    have r0:=range r hr
    have a0:=oldBound a ha
    have lhs : f p+f q=(2*B)*(word p+word q)+(digit p+digit q) := by unfold f productWord; ring
    have rhs : a+f r=(2*B)*word r+(a+digit r) := by unfold f productWord; ring
    rw [lhs,rhs] at eq
    exact free p hp q hq r hr (high_part (by omega : 0<2*B)
      (by omega : digit p+digit q<2*B) (by omega : a+digit r<2*B) eq)
  intro a ha c hc b hb d hd eq
  rcases ha with ha|⟨p,hp,rfl⟩ <;> rcases hb with hb|⟨q,hq,rfl⟩ <;>
    rcases hc with hc|⟨r,hr,rfl⟩ <;> rcases hd with hd|⟨s,hs,rfl⟩
  · exact old a ha c hc b hb d hd eq
  · have x:=oldBound a ha
    have y:=oldBound b hb
    have z:=above s hs
    omega
  · have x:=oldBound a ha
    have y:=oldBound b hb
    have z:=above r hr
    omega
  · have x:=oldBound a ha
    have y:=oldBound b hb
    have z:=above r hr
    omega
  · have x:=oldBound c hc
    have y:=oldBound d hd
    have z:=above q hq
    omega
  · have e:=mixed a c q s ha hc hq hs (by omega)
    exact Or.inl ⟨e.1,e.2⟩
  · have e:=mixed a d q r ha hd hq hr (by omega)
    exact Or.inr ⟨e.1,e.2⟩
  · exact False.elim (three r s q a hr hs hq ha (by omega))
  · have x:=oldBound c hc
    have y:=oldBound d hd
    have z:=above p hp
    omega
  · have e:=mixed b c p s hb hc hp hs (by omega)
    exact Or.inr ⟨e.2,e.1⟩
  · have e:=mixed b d p r hb hd hp hr (by omega)
    exact Or.inl ⟨e.2,e.1⟩
  · exact False.elim (three r s p b hr hs hp hb (by omega))
  · have x:=oldBound c hc
    have y:=oldBound d hd
    have z:=above p hp
    omega
  · exact False.elim (three p q s c hp hq hs hc (by omega))
  · exact False.elim (three p q r d hp hq hr hd (by omega))
  · exact fresh _ (inNew p hp) _ (inNew r hr) _ (inNew q hq) _ (inNew s hs) eq

end DenseSidon.MixedRadix.PrimeReconstruction
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.occupied_words_sumfree
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.graft_prefix
