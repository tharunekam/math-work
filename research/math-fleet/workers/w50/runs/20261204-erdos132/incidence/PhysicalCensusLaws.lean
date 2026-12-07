import DyadicPhysicalMinors
import FourPhysicalMarks
import FrozenAnchorLaws
import FrozenTripleLaws

namespace Erdos132.PhysicalCensusLaws
open Erdos132.PlanarGram Erdos132.PhysicalMinorCertificate Erdos132.DyadicPhysicalMinors

abbrev V := Fin 10
def Star (E : V→V→Bool) := ∃c,∀a b,E a b=true→a=c ∨ b=c
abbrev Common (E : V→V→Bool) (p q : V) := {a : V // E p a=false ∧ E q a=false}

/-- These local statements concern the original labelled points of the
entire configuration. The determinant table may use repeated row or column
labels, so its lists of indices need no independence assumption. -/
structure Laws (E : V→V→Bool) : Prop where
  sym : ∀a b,E a b=E b a
  ir : ∀a,E a a=false
  minor_zero : ∀o : V,∀row col : Fin 5→V,∀tab : Nat→Nat→Int,
    (∀i j : Fin 5,tab i.val j.val=indicator (E (row i) o)+
      indicator (E (col j) o)-indicator (E (row i) (col j)))→det5 tab%3=0
  four : ∀a b c d,E a b=true→E a c=true→E a d=true→E b c=true→E b d=true→E c d=true→False
  two : ∀a b c p q,a≠b→a≠c→b≠c→p≠q→E a b=false→E a c=false→E b c=false→
    (∀i,i=a ∨ i=b ∨ i=c→∀j,j=p ∨ j=q→E i j=true)→False
  common : ∀p q,p≠q→E p q=false→
    FrozenAnchorLaws.TriangleFree (fun a b : Common E p q => E a.val b.val=true) ∧
    FrozenAnchorLaws.Rectangle (fun a b : Common E p q => E a.val b.val=true)
  pendant : ∀a b c h,a≠b→a≠c→b≠c→b≠h→c≠h→
    (∀j,E a j=true↔j=h)→(∀j,E b j=true↔j=h)→(∀j,E c j=true↔j=h)→Star E

/-- The reflection obstructions apply to arbitrary pairs of actual placements.
The two arithmetic inputs are an identically zero centered five-minor and
the excluded monochromatic four-clique. -/
theorem of_tests (X Y : V→Plane) (E : V→V→Bool)
    (inj : Function.Injective X) (sym : ∀a b,E a b=E b a) (ir : ∀a,E a a=false)
    {h : ℝ} (positive : 0<h) (different : h≠1)
    (rule : ∀i j,sqDist (Y i) (Y j)=if E i j then h*sqDist (X i) (X j) else sqDist (X i) (X j))
    (minorTest : ∀o : V,∀row col : Fin 5→V,∀tab : Nat→Nat→Int,
      (∀i j : Fin 5,tab i.val j.val=indicator (E (row i) o)+
        indicator (E (col j) o)-indicator (E (row i) (col j)))→det5 tab%3=0)
    (cliqueTest : ∀a b c d,E a b=true→E a c=true→E a d=true→E b c=true→E b d=true→E c d=true→False) :
    Laws E := by
  classical
  have frozen (a b : V) (yes : E a b=false) : sqDist (Y a) (Y b)=sqDist (X a) (X b) := by
    simpa [yes] using rule a b
  have changed (a b : V) (yes : E a b=true) : sqDist (Y a) (Y b)=h*sqDist (X a) (X b) := by
    simpa [yes] using rule a b
  have distinct (a b : V) (yes : E a b=true) : X a≠X b := by
    intro eq
    have ab := inj eq
    subst b
    simp [ir] at yes
  have actual (a b : V) : E a b=true ↔ sqDist (Y a) (Y b)≠sqDist (X a) (X b) := by
    constructor
    · intro yes same
      have z : (h-1)*sqDist (X a) (X b)=0 := by linear_combination changed a b yes-same
      exact different (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sqDist_pos (distinct a b yes)).ne'))
    · intro ne
      cases test : E a b with
      | false => exact (ne (frozen a b test)).elim
      | true => rfl
  refine ⟨sym,ir,minorTest,cliqueTest,?_,?_,?_⟩
  · intro a b c p q ab ac bc pq fab fac fbc arms
    apply FrozenTripleLaws.two_centres X Y a b c p q h (inj.ne ab) (inj.ne ac) (inj.ne bc) (inj.ne pq)
      positive different (frozen _ _ fab) (frozen _ _ fac) (frozen _ _ fbc)
    · exact fun i hi j hj => changed i j (arms i hi j hj)
    · cases ep : E p q with
      | false => exact Or.inl (frozen p q ep)
      | true => exact Or.inr (changed p q ep)
  · intro p q pq base
    exact FrozenAnchorLaws.coordinate_free
      (fun i : Common E p q => X i.val) (fun i : Common E p q => Y i.val)
      (fun a b => E a.val b.val=true) (X p) (X q) (Y p) (Y q)
      (inj.ne pq) (frozen p q base) (fun i => frozen p i.val i.property.1)
      (fun i => frozen q i.val i.property.2) (fun a b => actual a.val b.val)
  · intro a b c hub ab ac bc bh ch sa sb sc
    exact ⟨hub,FrozenTripleLaws.pendant X Y (fun i j => E i j=true) a b c hub h different
      (inj.ne ab) (inj.ne ac) (inj.ne bc) bh ch distinct rule sa sb sc⟩


/-- Every physical pair of planar placements with dyadic marked squared lengths
satisfies each of the five geometric prune rules and the terminal-star rule. -/
theorem of_models (X Y : V→Plane) (E : V→V→Bool) (exponent : V→V→ℕ)
    (inj : Function.Injective X) (sym : ∀a b,E a b=E b a) (ir : ∀a,E a a=false)
    {x h : ℝ} (nx : x≠0) (positive : 0<h) (different : h≠1)
    (palette : ∀i j,E i j=true→sqDist (X i) (X j)=x*(4:ℝ)^exponent i j)
    (rule : ∀i j,sqDist (Y i) (Y j)=if E i j then h*sqDist (X i) (X j) else sqDist (X i) (X j)) :
    Laws E := by
  apply of_tests X Y E inj sym ir positive different rule
    (DyadicPhysicalMinors.test X Y E exponent nx different palette rule)
  intro a b c d ab ac ad bc bd cd
  exact FourPhysicalMarks.dyadic (X a) (X b) (X c) (X d) nx _ _ _ _ _ _
    (palette _ _ ab) (palette _ _ ac) (palette _ _ ad) (palette _ _ bc) (palette _ _ bd) (palette _ _ cd)

end Erdos132.PhysicalCensusLaws
#print axioms Erdos132.PhysicalCensusLaws.of_tests
#print axioms Erdos132.PhysicalCensusLaws.of_models
