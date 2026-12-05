import EisensteinExtremalWords

namespace Erdos132.EisensteinTipExtrema

open Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily Erdos132.EisensteinExtremalWords

def polar (x y : Site) : Int :=
  2*x.1*y.1-x.1*y.2-x.2*y.1+2*x.2*y.2

def adjoint (o : Site) : Site := (2*o.1-o.2,o.1+o.2)

def dual : Nat → Site → Site
  | 0,o => o
  | k+1,o => adjoint (dual k o)

theorem polar_step (o z : Site) : polar o (step z)=polar (adjoint o) z := by
  dsimp [polar,step,adjoint]
  grind

theorem polar_stretch (o : Site) (k : Nat) (z : Site) :
    polar o (stretch k z)=polar (dual k o) z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [stretch,ih,polar_step]; rfl

theorem dual_ne {o : Site} (nz : o≠(0,0)) (k : Nat) : dual k o ≠ (0,0) := by
  induction k with
  | zero => exact nz
  | succ k ih =>
    intro e
    apply ih
    have h1 := congrArg Prod.fst e
    have h2 := congrArg Prod.snd e
    apply Prod.ext <;> dsimp [dual,adjoint] at h1 h2 ⊢ <;> omega

theorem size_stretch (k : Nat) (z : Site) : size (stretch k z)=3^k*size z := by
  induction k generalizing z with
  | zero => simp [stretch]
  | succ k ih =>
    have step_size : size (step z)=3*size z := by
      dsimp [size,normSq,step]
      grind
    rw [stretch,ih,step_size,Int.pow_succ]
    grind

def score (o : Site) (k : Nat) (s : Tip) : Int := polar (dual k o) (point s)

theorem tip_energy (o : Site) (k : Nat) (s t : Tip) (st : s≠t) :
    energy o k (point s) (point t)=size o+3^k+score o k s-score o k t := by
  have diagonal (x y : Site) : size (plus x y)=size x+size y+polar x y := by
    dsimp [size,normSq,plus,polar]
    grind
  have norm : size (minus (point s) (point t))=1 := by
    cases s <;> cases t <;> first | rfl | contradiction
  unfold energy vector
  rw [diagonal,size_stretch,norm,polar_stretch,Int.mul_one]
  dsimp [score,polar,minus]
  grind

theorem score_not_constant {o : Site} (nz : o≠(0,0)) (k : Nat) :
    ¬ (score o k .origin=score o k .unit ∧ score o k .unit=score o k .negativeOmega) := by
  intro ⟨ab,bc⟩
  apply dual_ne nz k
  apply Prod.ext <;> dsimp [score,polar,point] at ab bc ⊢ <;> omega

def high (f : Tip → Int) (s : Tip) := ∀ i, f i≤f s
def low (f : Tip → Int) (s : Tip) := ∀ i, f s≤f i

/-- A longest edge between two translated terminal triangles joins a tip of
largest projection to one of smallest projection. -/
theorem exposed_tips (o : Site) (k : Nat) (s t : Tip) (st : s≠t)
    (maximum : ∀ a b, energy o k (point a) (point b)≤energy o k (point s) (point t)) :
    high (score o k) s ∧ low (score o k) t := by
  have rev := maximum t s
  rw [tip_energy _ _ _ _ st.symm,tip_energy _ _ _ _ st] at rev
  constructor
  · intro a
    by_cases eq : a=t
    · subst a; omega
    · have h := maximum a t
      rw [tip_energy _ _ _ _ eq,tip_energy _ _ _ _ st] at h
      omega
  · intro b
    by_cases eq : s=b
    · subst b; omega
    · have h := maximum s b
      rw [tip_energy _ _ _ _ eq,tip_energy _ _ _ _ st] at h
      omega

/-- On three nonconstant scores either the highest or the lowest tip is unique. -/
theorem unique_extreme (f : Tip → Int)
    (nf : ¬(f .origin=f .unit ∧ f .unit=f .negativeOmega)) :
    (∃ u, ∀ i, high f i → i=u) ∨ (∃ u, ∀ i, low f i → i=u) := by
  have hi (x : Tip) (strict : ∀ i, i≠x → f i<f x) : ∃ u, ∀ i, high f i → i=u := by
    refine ⟨x,?_⟩
    intro i top
    apply Classical.byContradiction
    intro ne
    have a := strict i ne
    have b := top x
    omega
  have lo (x : Tip) (strict : ∀ i, i≠x → f x<f i) : ∃ u, ∀ i, low f i → i=u := by
    refine ⟨x,?_⟩
    intro i bot
    apply Classical.byContradiction
    intro ne
    have a := strict i ne
    have b := bot x
    omega
  by_cases a : f .unit<f .origin ∧ f .negativeOmega<f .origin
  · left; apply hi .origin; intro i ne; cases i <;> simp_all
  by_cases b : f .origin<f .unit ∧ f .negativeOmega<f .unit
  · left; apply hi .unit; intro i ne; cases i <;> simp_all
  by_cases c : f .origin<f .negativeOmega ∧ f .unit<f .negativeOmega
  · left; apply hi .negativeOmega; intro i ne; cases i <;> simp_all
  by_cases d : f .origin<f .unit ∧ f .origin<f .negativeOmega
  · right; apply lo .origin; intro i ne; cases i <;> simp_all
  by_cases e : f .unit<f .origin ∧ f .unit<f .negativeOmega
  · right; apply lo .unit; intro i ne; cases i <;> simp_all
  right
  apply lo .negativeOmega
  intro i ne
  cases i <;> first | contradiction | omega

/-- For nonzero center displacement all maximal nonzero-tip pairs share
a source tip or all share a target tip. At most two choices remain. -/
theorem common_extreme_tip {o : Site} (nz : o≠(0,0)) (k : Nat) :
    (∃ s₀, ∀ s t : Tip, s≠t →
      (∀ a b, energy o k (point a) (point b)≤energy o k (point s) (point t)) → s=s₀) ∨
    (∃ t₀, ∀ s t : Tip, s≠t →
      (∀ a b, energy o k (point a) (point b)≤energy o k (point s) (point t)) → t=t₀) := by
  rcases unique_extreme (score o k) (score_not_constant nz k) with ⟨s₀,h⟩ | ⟨t₀,h⟩
  · exact Or.inl ⟨s₀,fun s t st top => h s (exposed_tips o k s t st top).1⟩
  · exact Or.inr ⟨t₀,fun s t st top => h t (exposed_tips o k s t st top).2⟩

end Erdos132.EisensteinTipExtrema

#print axioms Erdos132.EisensteinTipExtrema.common_extreme_tip
