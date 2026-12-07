import Regular14EqualityDefs
import Regular14OffsetSound

namespace Erdos132.RegularFourteenEqualityField

open RegularFourteenOffsets RegularFourteenOffsets.Cubic

def atValue (T h : ℝ) (x : Elem) : ℝ := value T x.1+h*value T x.2

section Semantics

variable {T h : ℝ} (root : T^3-T^2-2*T+1=0) (square : h^2=2+T)

theorem at_const (n : Int) : atValue T h (econst n)=(n:ℝ) := by
  simp [atValue,econst,value_constant]

theorem at_embed (a : Cubic) : atValue T h (embed a)=value T a := by
  simp [atValue,embed,value_constant]

theorem at_add (x y : Elem) : atValue T h (eadd x y)=atValue T h x+atValue T h y := by
  simp only [atValue,eadd,value_add]
  ring

theorem at_neg (x : Elem) : atValue T h (eneg x)= -atValue T h x := by
  simp only [atValue,eneg,value_neg]
  ring

theorem at_sub (x y : Elem) : atValue T h (esub x y)=atValue T h x-atValue T h y := by
  rw [esub,at_add,at_neg]
  ring

theorem at_mul (x y : Elem) : atValue T h (emul x y)=atValue T h x*atValue T h y := by
  have c : value T squareCoeff=2+T := by norm_num [squareCoeff,value] <;> ring
  simp only [atValue,emul,value_add,value_mul root,c]
  linear_combination -(value T x.2*value T y.2)*square

theorem at_ne_zero {x : Elem} (good : enorm x≠0) : atValue T h x≠0 := by
  intro bad
  apply value_ne_of_norm root good
  simp only [value_sub,value_sq root,value_mul root]
  have c : value T squareCoeff=2+T := by norm_num [squareCoeff,value] <;> ring
  rw [c,←square]
  change value T x.1+h*value T x.2=0 at bad
  linear_combination (value T x.1-h*value T x.2)*bad

end Semantics

def evaluate (T h b : ℝ) (s : Form) := atValue T h s.1+b*atValue T h s.2

theorem eval_diff (T h b : ℝ) (s t : Form) : evaluate T h b (diff s t)=evaluate T h b s-evaluate T h b t := by
  simp only [evaluate,diff,at_sub]
  ring

theorem numerator_sound {T h b : ℝ} (root : T^3-T^2-2*T+1=0) (square : h^2=2+T)
    {u den : Elem} (relation : b*atValue T h den=atValue T h u) (s : Form) :
    atValue T h (numerator u den s)=atValue T h den*evaluate T h b s := by
  simp only [numerator,at_add,at_mul root square,evaluate,←relation]
  ring

theorem resultant_sound {T h b : ℝ} (root : T^3-T^2-2*T+1=0) (square : h^2=2+T)
    {q d : Elem} (rel : b^2=atValue T h q*b+atValue T h d) (s : Form) :
    atValue T h (resultant q d s)=evaluate T h b s*evaluate T h (atValue T h q-b) s := by
  simp only [resultant,at_sub,at_add,at_mul root square,evaluate]
  linear_combination (atValue T h s.2)^2*rel

theorem no_match {T h b : ℝ} (root : T^3-T^2-2*T+1=0) (square : h^2=2+T)
    {q d : Elem} (rel : b^2=atValue T h q*b+atValue T h d) {s t : Form}
    (cert : enorm (resultant q d (diff s t))≠0) : evaluate T h b s≠evaluate T h b t := by
  intro same
  apply at_ne_zero root square cert
  rw [resultant_sound root square rel,eval_diff,same,sub_self,zero_mul]

theorem split {T h b : ℝ} (root : T^3-T^2-2*T+1=0) (square : h^2=2+T)
    {q d : Elem} (rel : b^2=atValue T h q*b+atValue T h d) {s : Form}
    (zero : resultant q d s=econst 0) :
    b*atValue T h s.2=atValue T h (eneg s.1) ∨
    b*atValue T h s.2=atValue T h (eadd (emul q s.2) s.1) := by
  have prod := resultant_sound root square rel s
  rw [zero,at_const,Int.cast_zero] at prod
  rcases mul_eq_zero.mp prod.symm with first|second
  · left
    rw [at_neg]
    change atValue T h s.1+b*atValue T h s.2=0 at first
    linarith
  · right
    rw [at_add,at_mul root square]
    change atValue T h s.1+(atValue T h q-b)*atValue T h s.2=0 at second
    linear_combination -second

#print axioms at_mul
#print axioms at_ne_zero
#print axioms numerator_sound
#print axioms resultant_sound
#print axioms no_match
#print axioms split

end Erdos132.RegularFourteenEqualityField
