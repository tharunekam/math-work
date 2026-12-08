import RamifiedGradeBlocks
import ResidueMatching

namespace Erdos132.RamifiedRareTransfer

open RamifiedLeadingNorm RamifiedGradeBlocks
open Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)

variable {R F : Type*} [CommRing R] [Field F]

abbrev Grade (F : Type*) [Zero F] :=
  Sum (ℕ × {d : F // d≠0}) (ℕ × {d : F // d≠0})

def delta : Grade F → F
  | .inl (_,d) => d.1
  | .inr (_,d) => d.1

theorem delta_ne (g : Grade F) : delta g≠0 := by
  rcases g with ⟨_,d⟩|⟨_,d⟩ <;> exact d.2

def Holds (rho : R →+* F) (pi unit : R) (h : ℕ) (q : R) : Grade F → Prop
  | .inl (a,d) => Leading rho pi q (2*a) (d.1^2)
  | .inr (b,d) => Leading rho pi q (2*h+1+2*b) (rho unit*d.1^2)

/-- Each nonzero difference pair has a grade. -/
theorem grade_exists (rho : R →+* F) (pi unit : R) (h : ℕ) (u v : R)
    (pz : rho pi=0) (ram : (2:R)=pi^(2*h+1)*unit)
    (complete : LeadingComplete rho pi) (ne : u≠0 ∨ v≠0) :
    ∃ g : Grade F, Holds rho pi unit h (Q u v) g := by
  rcases witness_exists rho pi h u v complete ne with ⟨a,d,dn,w⟩|⟨b,d,dn,w⟩
  · exact ⟨.inl (a,⟨d,dn⟩),even_sound rho pi unit h a d u v pz ram w⟩
  · exact ⟨.inr (b,⟨d,dn⟩),odd_sound rho pi unit h b d u v pz ram w⟩

/-- The norm itself, not the chosen representation, determines the grade. -/
theorem grade_unique [IsDomain R] [CharP F 2]
    (rho : R →+* F) (pi unit q : R) (h : ℕ)
    (pn : pi≠0) (pz : rho pi=0) (cn : rho unit≠0)
    (g t : Grade F) (hg : Holds rho pi unit h q g)
    (ht : Holds rho pi unit h q t) : g=t := by
  rcases g with ⟨a,d⟩|⟨a,d⟩ <;> rcases t with ⟨b,f⟩|⟨b,f⟩
  · obtain ⟨eq,ef⟩ := equal_even rho pi q pn pz d.2 f.2 hg ht
    have df : d=f := Subtype.ext ef
    subst b
    subst f
    rfl
  · exact False.elim (parity_disjoint rho pi q pn pz
      (by omega : (2*h+1)%2=1) (pow_ne_zero 2 d.2)
      (mul_ne_zero cn (pow_ne_zero 2 f.2)) hg ht)
  · exact False.elim (parity_disjoint rho pi q pn pz
      (by omega : (2*h+1)%2=1) (pow_ne_zero 2 f.2)
      (mul_ne_zero cn (pow_ne_zero 2 d.2)) ht hg)
  · obtain ⟨eq,ef⟩ := equal_odd rho pi q pn pz (2*h+1) cn d.2 f.2 hg ht
    have df : d=f := Subtype.ext ef
    subst b
    subst f
    rfl

def key (pi : R) (h : ℕ) (u v : R) : Grade F → Set R × Set R
  | .inl (a,_) => (Prefix pi a u,Prefix pi (a-h) v)
  | .inr (b,_) => (Prefix pi (h+b+1) u,Prefix pi b v)

noncomputable def selectedDigit (rho : R →+* F) (pi : R)
    (u v : R) : Grade F → F
  | .inl (a,_) => digit rho pi a u
  | .inr (b,_) => digit rho pi b v

private theorem char_two [CharP F 2] (d : F) : d+d=0 := by
  have hz : (2 : F) = 0 := by
    exact_mod_cast (CharP.cast_eq_zero F 2)
  rw [← two_mul, hz, zero_mul]

private theorem difference_iff [CharP F 2] (x y d : F) :
    x-y=d ↔ x+d=y := by
  have dd := char_two d
  constructor
  · intro eq
    have hx := sub_eq_iff_eq_add.mp eq
    calc
      x+d=(d+y)+d := by rw [hx]
      _=y+(d+d) := by ring
      _=y := by rw [dd,add_zero]
  · intro eq
    calc
      x-y=x-(x+d) := by rw [eq]
      _= -d := by ring
      _= -d+(d+d) := by rw [dd,add_zero]
      _=d := by ring

/-- The grade graph is exactly the graph of paired nonzero residue digits
inside the two prescribed prefix classes. -/
theorem model [IsDomain R] [CharP F 2]
    (rho : R →+* F) (pi unit : R) (h : ℕ)
    (pn : pi≠0) (pz : rho pi=0) (cn : rho unit≠0)
    (ram : (2:R)=pi^(2*h+1)*unit) (complete : LeadingComplete rho pi)
    (u1 u2 v1 v2 : R) (ne : u1-u2≠0 ∨ v1-v2≠0) (g : Grade F) :
    Holds rho pi unit h (Q (u1-u2) (v1-v2)) g ↔
      key pi h u1 v1 g=key pi h u2 v2 g ∧
        selectedDigit rho pi u1 v1 g+delta g=selectedDigit rho pi u2 v2 g := by
  rcases g with ⟨a,d⟩|⟨b,d⟩
  · simp only [Holds,key,selectedDigit,delta,Prod.mk.injEq]
    rw [even_block rho pi unit h a d.1 u1 u2 v1 v2 pn pz cn ram complete ne d.2]
    rw [difference_iff]
    tauto
  · simp only [Holds,key,selectedDigit,delta,Prod.mk.injEq]
    rw [odd_block rho pi unit h b d.1 u1 u2 v1 v2 pn pz cn ram complete ne d.2]
    rw [difference_iff]
    tauto

/-- The existing geometric bichromatic-diameter theorem now applies to
any model in a ring with odd dyadic ramification and leading factors.
The equal-distance transfer is enough: unequal distances may coalesce
in the coordinate-ring model, as long as different sites separate. -/
theorem profile_bound [IsDomain R] [CharP F 2] [LinearOrder F]
    (A : Finset Plane) (rho : R →+* F) (pi unit : R) (h : ℕ)
    (pn : pi≠0) (pz : rho pi=0) (cn : rho unit≠0)
    (ram : (2:R)=pi^(2*h+1)*unit) (complete : LeadingComplete rho pi)
    (u v : Plane → R)
    (separate : ∀ x ∈ A, ∀ y ∈ A, x≠y → u x-u y≠0 ∨ v x-v y≠0)
    (transfer : ∀ x ∈ A, ∀ y ∈ A, ∀ x' ∈ A, ∀ y' ∈ A,
      dist x y=dist x' y' → Q (u x-u y) (v x-v y)=Q (u x'-u y') (v x'-v y')) :
    A.card ≤ 2^(rareDistances A).card := by
  classical
  let q (x y : Plane) := Q (u x-u y) (v x-v y)
  let P (d : ℝ) (g : Grade F) : Prop :=
    ∀ x ∈ A, ∀ y ∈ A, x≠y → dist x y=d → Holds rho pi unit h (q x y) g
  let label (d : ℝ) : Grade F :=
    if hs : ∃ g, P d g then Classical.choose hs else .inl (0,⟨1,one_ne_zero⟩)
  have good (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) (ne : x≠y) :
      Holds rho pi unit h (q x y) (label (dist x y)) := by
    obtain ⟨g,hg⟩ := grade_exists rho pi unit h (u x-u y) (v x-v y) pz ram complete
      (separate x hx y hy ne)
    have ex : ∃ g, P (dist x y) g := by
      refine ⟨g,?_⟩
      intro a ha b hb _ same
      change Holds rho pi unit h (Q (u a-u b) (v a-v b)) g
      rw [transfer a ha b hb x hx y hy same]
      exact hg
    have spec : P (dist x y) (Classical.choose ex) := Classical.choose_spec ex
    dsimp only [label]
    rw [dif_pos ex]
    exact spec x hx y hy ne rfl
  apply Erdos132.ResidueMatching.card_le_of_leading_difference A label
    (fun g x => key pi h (u x) (v x) g)
    (fun g x => selectedDigit rho pi (u x) (v x) g)
    delta delta_ne char_two
  intro x hx y hy ne g
  have gl := good x hx y hy ne
  have equiv := model rho pi unit h pn pz cn ram complete
    (u x) (u y) (v x) (v y) (separate x hx y hy ne) g
  constructor
  · intro eq
    apply equiv.mp
    rw [←eq]
    exact gl
  · intro hg
    exact grade_unique rho pi unit (q x y) h pn pz cn (label (dist x y)) g gl (equiv.mpr hg)

/-- A common real embedding of the coordinate ring discharges both
model requirements; common nonzero rescaling is allowed. -/
theorem real_coordinates [IsDomain R] [CharP F 2] [LinearOrder F]
    (A : Finset Plane) (rho : R →+* F) (pi unit : R) (h : ℕ)
    (pn : pi≠0) (pz : rho pi=0) (cn : rho unit≠0)
    (ram : (2:R)=pi^(2*h+1)*unit) (complete : LeadingComplete rho pi)
    (real : R →+* ℝ) (inj : Function.Injective real) (mark : Plane → R × R)
    (scale : ℝ) (sn : scale≠0)
    (coordinates : ∀ x ∈ A, real (mark x).1=scale*x 0 ∧ real (mark x).2=scale*x 1) :
    A.card ≤ 2^(rareDistances A).card := by
  let u (x : Plane) := (mark x).1+(mark x).2
  let v (x : Plane) := (mark x).2
  have metric (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) :
      real (Q (u x-u y) (v x-v y))=scale^2*(dist x y)^2 := by
    have e : u x-u y=((mark x).1-(mark y).1)+(v x-v y) := by
      dsimp only [u,v]
      ring
    change real (Q (u x-u y) (v x-v y))=scale^2*sqDist x y
    rw [e,chart,sqDist_coords]
    simp only [v,map_add,map_pow,map_sub,(coordinates x hx).1,(coordinates x hx).2,
      (coordinates y hy).1,(coordinates y hy).2]
    ring
  apply profile_bound A rho pi unit h pn pz cn ram complete u v
  · intro x hx y hy ne
    by_contra! bad
    have zero := metric x hx y hy
    rw [bad.1,bad.2] at zero
    simp only [Q,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_mul,sub_zero,
      add_zero,map_zero] at zero
    exact (mul_ne_zero (pow_ne_zero 2 sn) (pow_ne_zero 2 (dist_pos.mpr ne).ne')) zero.symm
  · intro x hx y hy x' hx' y' hy' eq
    apply inj
    rw [metric x hx y hy,metric x' hx' y' hy',eq]

/-- In particular the all-cardinalities first assertion holds in every
such real coordinate-ring model. -/
theorem two_rare [IsDomain R] [CharP F 2] [LinearOrder F]
    (A : Finset Plane) (rho : R →+* F) (pi unit : R) (h : ℕ)
    (pn : pi≠0) (pz : rho pi=0) (cn : rho unit≠0)
    (ram : (2:R)=pi^(2*h+1)*unit) (complete : LeadingComplete rho pi)
    (real : R →+* ℝ) (inj : Function.Injective real) (mark : Plane → R × R)
    (scale : ℝ) (sn : scale≠0)
    (coordinates : ∀ x ∈ A, real (mark x).1=scale*x 0 ∧ real (mark x).2=scale*x 1)
    (many : 5≤A.card) : 2≤(rareDistances A).card := by
  have bound := real_coordinates A rho pi unit h pn pz cn ram complete real inj mark scale sn coordinates
  by_contra! bad
  have small : (rareDistances A).card≤1 := by omega
  have pow := Nat.pow_le_pow_right (by decide : 0<2) small
  norm_num at pow
  omega

end Erdos132.RamifiedRareTransfer

#print axioms Erdos132.RamifiedRareTransfer.delta_ne
#print axioms Erdos132.RamifiedRareTransfer.grade_exists
#print axioms Erdos132.RamifiedRareTransfer.grade_unique
#print axioms Erdos132.RamifiedRareTransfer.model
#print axioms Erdos132.RamifiedRareTransfer.profile_bound
#print axioms Erdos132.RamifiedRareTransfer.real_coordinates
#print axioms Erdos132.RamifiedRareTransfer.two_rare
