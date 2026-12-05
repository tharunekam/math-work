module
prelude
public import BosePairFibers
public import Init.Omega

@[expose] public section
namespace Erdos41.BoseIntegerFibers
open Lean.Grind CyclicCubicRoots BosePairFibers
variable {K : Type} [Field K]

def SumSite (A : Int → Prop) (z : Int) : Prop := ∃ a b, A a ∧ A b ∧ z=a+b
def IntegerFiber (A : Int → Prop) (h z : Int) : Prop := SumSite A z ∧ SumSite A (z+h)

private theorem factor_nonzero {σ : Cycle K} {t d : K} (tn : ¬Fixed σ t)
    (df : Fixed σ d) : t+d≠0 := by
  intro eq
  have h := congrArg σ.map eq
  rw [σ.add,σ.zero,df] at h
  apply tn
  change σ.map t=t
  grind only

private theorem encoded_pair {A : Int → Prop} {σ : Cycle K} {t : K} {e : Int → K}
    (hom : ∀ a b, e (a+b)=e a*e b)
    (base : ∀ x, A x → ∃ i, Fixed σ i ∧ e x=t+i)
    {z : Int} (hz : SumSite A z) : PairSite σ t (e z) := by
  obtain ⟨x,y,hx,hy,rfl⟩ := hz
  obtain ⟨i,fi,ex⟩ := base x hx
  obtain ⟨j,fj,ey⟩ := base y hy
  exact ⟨i,j,fi,fj,by rw [hom,ex,ey]⟩

/-- Injectivity of the parameter lift on vertices implies exact injectivity
on ordinary integer pair sites, using the Bose B₂ property after encoding. -/
theorem pair_injective {A : Int → Prop} {σ : Cycle K} {t : K} {e : Int → K}
    (tn : ¬Fixed σ t) (hom : ∀ a b, e (a+b)=e a*e b)
    (base : ∀ x, A x → ∃ i, Fixed σ i ∧ e x=t+i)
    (inj : ∀ a b, A a → A b → e a=e b → a=b)
    {z w : Int} (hz : SumSite A z) (hw : SumSite A w) (eq : e z=e w) : z=w := by
  obtain ⟨x,y,hx,hy,rfl⟩ := hz
  obtain ⟨u,v,hu,hv,rfl⟩ := hw
  obtain ⟨i,fi,ex⟩ := base x hx
  obtain ⟨j,fj,ey⟩ := base y hy
  obtain ⟨k,fk,eu⟩ := base u hu
  obtain ⟨l,fl,ev⟩ := base v hv
  rw [hom,hom,ex,ey,eu,ev] at eq
  have padded : (t+0)*(t+i)*(t+j)=(t+0)*(t+k)*(t+l) := by grind only
  have perm := bose_line tn σ.zero fi fj σ.zero fk fl padded
  have pair : [i,j].Perm [k,l] := perm.cons_inv
  have cases := pair.mem_iff.mp (show i∈[i,j] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases
  rcases cases with ik|il
  · subst k
    have xu := inj x u hx hu (ex.trans eu.symm)
    have yv := inj y v hy hv ((ey.trans (cancel_left (factor_nonzero tn fi) eq)).trans ev.symm)
    omega
  · subst l
    have xv := inj x v hx hv (ex.trans ev.symm)
    have relation : (t+i)*(t+j)=(t+i)*(t+k) := by grind only
    have yu := inj y u hy hu ((ey.trans (cancel_left (factor_nonzero tn fi) relation)).trans eu.symm)
    omega

private noncomputable def decode (A : Int → Prop) (e : Int → K) (k : K) : Int := by
  classical
  exact if h : ∃ z, SumSite A z ∧ e z=k then Classical.choose h else 0

omit [Field K] in
private theorem decode_site {A : Int → Prop} {e : Int → K}
    (inj : ∀ {x y}, SumSite A x → SumSite A y → e x=e y → x=y) {z : Int} (hz : SumSite A z) :
    decode A e (e z)=z := by
  classical
  have ex : ∃ u, SumSite A u ∧ e u=e z := ⟨z,hz,rfl⟩
  have s := Classical.choose_spec ex
  unfold decode
  rw [dif_pos ex]
  exact inj s.1 hz s.2

/-- For any injective integer lift of vertices in a cubic Bose line, every
nonzero ordinary pair-shift fiber is B₃ with respect to ordinary addition. -/
theorem integer_fiber_b3 {A : Int → Prop} {σ : Cycle K} {t : K} {e : Int → K}
    (tn : ¬Fixed σ t) (hom : ∀ a b, e (a+b)=e a*e b)
    (base : ∀ x, A x → ∃ i, Fixed σ i ∧ e x=t+i)
    (inj : ∀ a b, A a → A b → e a=e b → a=b) {h p q r u v w : Int} (hn : h≠0)
    (fp : IntegerFiber A h p) (fq : IntegerFiber A h q) (fr : IntegerFiber A h r)
    (fu : IntegerFiber A h u) (fv : IntegerFiber A h v) (fw : IntegerFiber A h w)
    (eq : p+q+r=u+v+w) : [p,q,r].Perm [u,v,w] := by
  have sinj {i j} := @pair_injective K _ A σ t e tn hom base inj i j
  have en : e h≠1 := by
    intro eh
    have eql : e (p+h)=e p := by rw [hom,eh]; grind only
    have same := sinj fp.2 fp.1 eql
    omega
  have row {z} (f : IntegerFiber A h z) : Fiber σ t (e h) (e z) := by
    refine ⟨encoded_pair hom base f.1,?_⟩
    have top := encoded_pair hom base f.2
    rw [hom] at top
    rw [show e h*e z=e z*e h by grind only]
    exact top
  have product := congrArg e eq
  simp only [hom] at product
  have perm := fiber_b3 tn en (row fp) (row fq) (row fr) (row fu) (row fv) (row fw) product
  have back := perm.map (decode A e)
  simpa only [List.map_cons,List.map_nil,decode_site sinj fp.1,decode_site sinj fq.1,
    decode_site sinj fr.1,decode_site sinj fu.1,decode_site sinj fv.1,decode_site sinj fw.1] using back

/-- No eight-site integer cube with all three sides nonzero can occur among
the pair sums. Side directions may coincide or have opposite signs. -/
theorem integer_no_cube {A : Int → Prop} {σ : Cycle K} {t : K} {e : Int → K}
    (tn : ¬Fixed σ t) (hom : ∀ a b, e (a+b)=e a*e b)
    (base : ∀ x, A x → ∃ i, Fixed σ i ∧ e x=t+i)
    (inj : ∀ a b, A a → A b → e a=e b → a=b) {h i j z : Int} (hn : h≠0)
    (f00 : IntegerFiber A h z) (f10 : IntegerFiber A h (z+i))
    (f01 : IntegerFiber A h (z+j)) (f11 : IntegerFiber A h (z+i+j)) : i=0 ∨ j=0 := by
  have p := integer_fiber_b3 tn hom base inj hn f00 f00 f11 f00 f10 f01 (by omega)
  have m := p.cons_inv.mem_iff.mp (show z∈[z,z+i+j] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  omega

end Erdos41.BoseIntegerFibers
#print axioms Erdos41.BoseIntegerFibers.pair_injective
#print axioms Erdos41.BoseIntegerFibers.integer_fiber_b3
#print axioms Erdos41.BoseIntegerFibers.integer_no_cube
