prelude
import SeparatedGluing
import Init.Data.Nat.Dvd

namespace DenseSidon.Blocks
open DenseSidon.Greedy

/-- The Erdős–Turán block indexed by the residues 0 through p−1. -/
def parabola (p i : Nat) : Nat := 2*p*i + (i*i)%p
def primeBlock (p x : Nat) : Prop := ∃ i, i<p ∧ x=parabola p i

private theorem parabola_parts {p a b c d : Nat} (hp : 0<p)
    (eq : parabola p a + parabola p b = parabola p c + parabola p d) :
    a+b=c+d ∧ (a*a+b*b)%p=(c*c+d*d)%p := by
  let r (x : Nat) := (x*x)%p
  have low (x : Nat) : r x < p := Nat.mod_lt _ hp
  have left := congrArg (·%(2*p)) eq
  have norm (x y : Nat) : parabola p x+parabola p y = r x+r y + (2*p)*(x+y) := by
    simp only [parabola,r,Nat.mul_add]
    omega
  rw [norm,norm,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show r a+r b<2*p by have := low a; have := low b; omega),
      Nat.mod_eq_of_lt (show r c+r d<2*p by have := low c; have := low d; omega)] at left
  rw [norm,norm,left] at eq
  have mulEq := Nat.add_left_cancel eq
  refine ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0<2*p) mulEq,?_⟩
  rw [Nat.add_mod (a*a) (b*b) p,Nat.add_mod (c*c) (d*d) p]
  exact congrArg (·%p) left

private theorem smaller_impossible {p a b c d : Nat} (hp : 2<p)
    (prime : ∀ x y : Nat, p∣x*y → p∣x ∨ p∣y)
    (ac : a<c) (cd : c≤d) (dm : d<p) (cm : c<p)
    (sum : a+b=c+d) (sq : (a*a+b*b)%p=(c*c+d*d)%p) : False := by
  let t := c-a
  let v := d-a
  have ct : c=a+t := by dsimp [t]; omega
  have dv : d=a+v := by dsimp [v]; omega
  have bt : b=a+v+t := by omega
  have prod : a*a+b*b-(c*c+d*d)=2*(t*v) := by
    rw [bt,ct,dv]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm t a,Nat.mul_comm v a,Nat.mul_comm t v]
    omega
  have divides := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq sq)
  rw [prod] at divides
  rcases prime _ _ divides with two | pair
  · have := Nat.le_of_dvd (by decide : 0<2) two; omega
  · rcases prime _ _ pair with ht | hv
    · have := Nat.le_of_dvd (by dsimp [t]; omega : 0<t) ht; dsimp [t] at *; omega
    · have := Nat.le_of_dvd (by dsimp [v]; omega : 0<v) hv; dsimp [v] at *; omega

private theorem same_ordered {p a b c d : Nat} (hp : 2<p)
    (prime : ∀ x y : Nat, p∣x*y → p∣x ∨ p∣y)
    (ab : a≤b) (cd : c≤d) (ha : a<p) (hb : b<p) (hc : c<p) (hd : d<p)
    (eq : parabola p a + parabola p b = parabola p c + parabola p d) : a=c ∧ b=d := by
  obtain ⟨sum,sq⟩ := parabola_parts (by omega) eq
  by_cases ac : a<c
  · exact False.elim (smaller_impossible hp prime ac cd hd hc sum sq)
  by_cases ca : c<a
  · exact False.elim (smaller_impossible hp prime ca ab hb ha sum.symm sq.symm)
  omega

theorem primeBlock_sidon {p : Nat} (hp : 2<p)
    (prime : ∀ x y : Nat, p∣x*y → p∣x ∨ p∣y) : Sidon (primeBlock p) := by
  rintro _ _ _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩ ⟨d,hd,rfl⟩ eq
  rcases Nat.le_total a b with ab | ba <;> rcases Nat.le_total c d with cd | dc
  · obtain ⟨rfl,rfl⟩ := same_ordered hp prime ab cd ha hb hc hd eq; simp
  · obtain ⟨rfl,rfl⟩ := same_ordered hp prime ab dc ha hb hd hc (by omega); simp
  · obtain ⟨rfl,rfl⟩ := same_ordered hp prime ba cd hb ha hc hd (by omega); simp
  · obtain ⟨rfl,rfl⟩ := same_ordered hp prime ba dc hb ha hd hc (by omega); simp

theorem parabola_spacing {p i j : Nat} (pos : 0<p) (lt : i<j) :
    parabola p i + p < parabola p j := by
  have steps := Nat.mul_le_mul_left (2*p) (show i+1≤j by omega)
  rw [Nat.mul_add,Nat.mul_one] at steps
  have rem := Nat.mod_lt (i*i) pos
  unfold parabola
  omega

theorem parabola_bound {p i : Nat} (hi : i<p) : parabola p i+p < 2*p*p := by
  have bound := parabola_spacing (p:=p) (by omega) hi
  simpa [parabola] using bound

end DenseSidon.Blocks
#print axioms DenseSidon.Blocks.primeBlock_sidon
#print axioms DenseSidon.Blocks.parabola_spacing
#print axioms DenseSidon.Blocks.parabola_bound
