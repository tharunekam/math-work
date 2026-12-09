import ThreeEllipticTorsionQuotient

namespace BealCM

/-- The actual subgroup of N-torsion elements of an additive point group. -/
def ellipticPointTorsion (N : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A where
  carrier := {x | N • x=0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by change N • (x+y)=0; simp [nsmul_add,hx,hy]
  neg_mem' {x} hx := by change N • (-x)=0; simp [hx]

def endOnPointTorsion {A : Type*} [AddCommGroup A] (N : ℕ) (T : A →+ A) :
    ellipticPointTorsion N A →+ ellipticPointTorsion N A where
  toFun x := ⟨T x.val,by
    change N • T x.val=0
    rw [←map_nsmul,x.property,map_zero]⟩
  map_zero' := Subtype.ext T.map_zero
  map_add' x y := Subtype.ext (T.map_add x.val y.val)

/-- On a quotient of the finite pⁿ-torsion subgroup itself, the wild
inertia fixed part vanishes; a map out of the full divisible group of
geometric points is unnecessary. -/
theorem three_wild_finite_torsion_quotient {k V : Type*} [Field k] [CharP k 3] [DecidableEq k]
    [AddCommGroup V] (a b : k) (ha : a≠0) (hb : b^3+a*b=0) (hb₀ : b≠0)
    (N : ℕ) (hN : Nat.Coprime 3 N) (S : V →+ V)
    (P : ellipticPointTorsion N (threeAffine a).Point →+ V) (hs : Function.Surjective P)
    (he : ∀ x, P (endOnPointTorsion N (threeTranslateHom a b ha hb) x)=S (P x))
    (v : V) (hv : S v=v) : v=0 := by
  let T := endOnPointTorsion N (threeTranslateHom a b ha hb)
  have hc (x) : T (T (T x))=x := Subtype.ext (three_translate_cube a b ha hb x.val)
  have hf (x) (hx : T x=x) : x=0 := Subtype.ext
    ((three_translate_fixed_iff a b ha hb hb₀ x.val).mp (congrArg Subtype.val hx))
  have hn : N • v=0 := by
    obtain ⟨x,rfl⟩ := hs v
    rw [←map_nsmul]
    have hz : N • x=0 := Subtype.ext x.property
    rw [hz,map_zero]
  exact wild_fixed_free_quotient T S P hs he hc hf N hN v hn hv

/-- The inverse limit defining the geometric p-adic Tate module, presented
as pⁿ-torsion sequences with transition maps multiplication by p. -/
def geometricTateModule (p : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup (ℕ → A) where
  carrier := {x | ∀ n, p^n • x n=0 ∧ p • x (n+1)=x n}
  zero_mem' := by intro n; simp
  add_mem' {x y} hx hy := by
    intro n
    obtain ⟨hx₁,hx₂⟩ := hx n
    obtain ⟨hy₁,hy₂⟩ := hy n
    simp [nsmul_add,hx₁,hx₂,hy₁,hy₂]
  neg_mem' {x} hx := by
    intro n
    obtain ⟨h₁,h₂⟩ := hx n
    simp [h₁,h₂]

def endOnGeometricTate {A : Type*} [AddCommGroup A] (p : ℕ) (T : A →+ A) :
    geometricTateModule p A →+ geometricTateModule p A where
  toFun x := ⟨fun n => T (x.val n),by
    intro n
    obtain ⟨h₁,h₂⟩ := x.property n
    simp only [←map_nsmul,h₁,h₂,map_zero,and_self]⟩
  map_zero' := Subtype.ext (funext (fun _ => T.map_zero))
  map_add' x y := Subtype.ext (funext (fun n => T.map_add (x.val n) (y.val n)))

/-- The actual geometric Tate module of either stable elliptic component
has trivial fixed subgroup for a nonidentity wild translation. -/
theorem three_wild_fixed_geometric_tate {k : Type*} [Field k] [CharP k 3] [DecidableEq k]
    (a b : k) (ha : a≠0) (hb : b^3+a*b=0) (hb₀ : b≠0) (p : ℕ)
    (x : geometricTateModule p (threeAffine a).Point) :
    endOnGeometricTate p (threeTranslateHom a b ha hb) x=x ↔ x=0 := by
  constructor
  · intro h
    apply Subtype.ext; funext n
    apply (three_translate_fixed_iff a b ha hb hb₀ (x.val n)).mp
    exact congrFun (congrArg Subtype.val h) n
  · rintro rfl; exact map_zero _

/-- In the tame case the square-negation calculation likewise eliminates
every fixed compatible sequence at any registered p. -/
theorem three_tame_fixed_geometric_tate {k : Type*} [Field k] [CharP k 3] [DecidableEq k]
    (u a b : k) (h₂ : u^2=-1) (h₄ : u^4=1) (ha : a≠0) (hb : b^3+a*b=0)
    (p : ℕ) (hp : p.Prime) (hp₁₁₃ : 113≤p) (x : geometricTateModule p (threeAffine a).Point)
    (h : ∀ n, threeQuarticPointAction u a b h₄ ha hb (x.val n)=x.val n) : x=0 := by
  apply Subtype.ext; funext n
  exact (registered_tame_three_fixed_torsion u a b h₂ h₄ ha hb p n hp hp₁₁₃
    (x.val n) (x.property n).1).mp (h n)

#print axioms three_wild_finite_torsion_quotient
#print axioms three_wild_fixed_geometric_tate
#print axioms three_tame_fixed_geometric_tate
end BealCM
