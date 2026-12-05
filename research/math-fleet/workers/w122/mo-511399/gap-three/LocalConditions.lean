import Init

/-! Necessary conditions for the all-nonsquare factor pattern in the two gap-three
coefficient triples for MathOverflow 511399. The input is x and the least
coefficient is a. The squarefree-kernel classification is an input to these lemmas. -/

namespace GapThree

theorem forwardTriangle (a x u v w : Nat)
    (h₁ : a * x + 1 = 3 * u^2) (h₂ : (a+1) * x + 1 = 2 * v^2)
    (h₃ : (a+3) * x + 1 = 6 * w^2) :
    v^2 = u^2 + w^2 ∧ x + u^2 = 2*w^2 := by
  simp only [Nat.add_mul, Nat.one_mul] at *
  omega

theorem reflectedTriangle (a x u v w : Nat)
    (h₁ : a * x + 1 = 6 * w^2) (h₂ : (a+2) * x + 1 = 2 * v^2)
    (h₃ : (a+3) * x + 1 = 3 * u^2) :
    v^2 = u^2 + w^2 ∧ x + 2*w^2 = u^2 := by
  simp only [Nat.add_mul] at *
  omega

private abbrev red (m : Nat) [NeZero m] (t : Nat) := Fin.ofNat m t

private theorem redAdd (m : Nat) [NeZero m] (a b : Nat) :
    red m (a+b) = red m a + red m b := by
  apply Fin.ext
  exact Nat.add_mod a b m

private theorem redMul (m : Nat) [NeZero m] (a b : Nat) :
    red m (a*b) = red m a * red m b := by
  apply Fin.ext
  exact Nat.mul_mod a b m

private abbrev squareClass {m : Nat} (d y : Fin m) := ∃ z : Fin m, y = d*z*z

private theorem reduceFactor (m : Nat) [NeZero m] (a offset x d z : Nat)
    (h : (a+offset)*x + 1 = d*z^2) :
    squareClass (red m d) ((red m a + red m offset)*red m x + red m 1) := by
  refine ⟨red m z, ?_⟩
  replace h := congrArg (red m) h
  simpa only [Nat.pow_two, redAdd, redMul, Fin.mul_assoc] using h

private abbrev fwd {m : Nat} [NeZero m] (a x : Fin m) :=
  squareClass 3 ((a+0)*x+1) ∧ squareClass 2 ((a+1)*x+1) ∧ squareClass 6 ((a+3)*x+1)

private abbrev rev {m : Nat} [NeZero m] (a x : Fin m) :=
  squareClass 6 ((a+0)*x+1) ∧ squareClass 2 ((a+2)*x+1) ∧ squareClass 3 ((a+3)*x+1)

private theorem forwardLocal (m : Nat) [NeZero m] (a x u v w : Nat)
    (h₁ : a*x+1 = 3*u^2) (h₂ : (a+1)*x+1 = 2*v^2)
    (h₃ : (a+3)*x+1 = 6*w^2) : fwd (red m a) (red m x) :=
  ⟨reduceFactor m a 0 x 3 u h₁, reduceFactor m a 1 x 2 v h₂, reduceFactor m a 3 x 6 w h₃⟩

private theorem reflectedLocal (m : Nat) [NeZero m] (a x u v w : Nat)
    (h₁ : a*x+1 = 6*w^2) (h₂ : (a+2)*x+1 = 2*v^2)
    (h₃ : (a+3)*x+1 = 3*u^2) : rev (red m a) (red m x) :=
  ⟨reduceFactor m a 0 x 6 w h₁, reduceFactor m a 2 x 2 v h₂, reduceFactor m a 3 x 3 u h₃⟩

private theorem forwardTable24 : ∀ a x : Fin 24, fwd a x ↔ a = 22 ∧ x = 23 := by decide +kernel
private theorem reflectedTable24 : ∀ a x : Fin 24, rev a x ↔ a = 23 ∧ x = 1 := by decide +kernel

theorem forwardMod24 (a x u v w : Nat)
    (h₁ : a*x+1 = 3*u^2) (h₂ : (a+1)*x+1 = 2*v^2)
    (h₃ : (a+3)*x+1 = 6*w^2) : a%24 = 22 ∧ x%24 = 23 := by
  obtain ⟨ha,hx⟩ := (forwardTable24 _ _).mp (forwardLocal 24 a x u v w h₁ h₂ h₃)
  exact ⟨congrArg Fin.val ha, congrArg Fin.val hx⟩

theorem reflectedMod24 (a x u v w : Nat)
    (h₁ : a*x+1 = 6*w^2) (h₂ : (a+2)*x+1 = 2*v^2)
    (h₃ : (a+3)*x+1 = 3*u^2) : a%24 = 23 ∧ x%24 = 1 := by
  obtain ⟨ha,hx⟩ := (reflectedTable24 _ _).mp (reflectedLocal 24 a x u v w h₁ h₂ h₃)
  exact ⟨congrArg Fin.val ha, congrArg Fin.val hx⟩

private theorem forwardFactor16 : ∀ a x : Fin 16, fwd a x → (a+3)*x+1 = 0 := by decide +kernel
private theorem reflectedFactor16 : ∀ a x : Fin 16, rev a x → (a+0)*x+1 = 0 := by decide +kernel
private theorem sixSquare16 : ∀ w : Fin 16, 6*w*w = 0 → w.val%4 = 0 := by decide +kernel

private theorem r16one : red 16 1 = (1 : Fin 16) := by decide
private theorem r16three : red 16 3 = (3 : Fin 16) := by decide
private theorem r16six : red 16 6 = (6 : Fin 16) := by decide

private theorem multiple96 (z w : Nat) (h : z = 6*w^2) (hz : red 16 z = 0) : 96 ∣ z := by
  have heq : red 16 z = 6*(red 16 w)*(red 16 w) := by
    simpa only [Nat.pow_two, redMul, Fin.mul_assoc, r16six] using congrArg (red 16) h
  have hw := sixSquare16 (red 16 w) (heq.symm.trans hz)
  change (w%16)%4 = 0 at hw
  have he : w = 4*(w/4) := by omega
  refine ⟨(w/4)^2, ?_⟩
  calc z = 6*w^2 := h
       _ = 6*(4*(w/4))^2 := by conv => lhs; rw [he]
       _ = 96*(w/4)^2 := by grind

theorem forwardMod96 (a x u v w : Nat)
    (h₁ : a*x+1 = 3*u^2) (h₂ : (a+1)*x+1 = 2*v^2)
    (h₃ : (a+3)*x+1 = 6*w^2) : 96 ∣ (a+3)*x+1 := by
  apply multiple96 _ w h₃
  simpa only [redAdd, redMul, r16three, r16one] using forwardFactor16 _ _ (forwardLocal 16 a x u v w h₁ h₂ h₃)

theorem reflectedMod96 (a x u v w : Nat)
    (h₁ : a*x+1 = 6*w^2) (h₂ : (a+2)*x+1 = 2*v^2)
    (h₃ : (a+3)*x+1 = 3*u^2) : 96 ∣ a*x+1 := by
  apply multiple96 _ w h₁
  have hz := reflectedFactor16 _ _ (reflectedLocal 16 a x u v w h₁ h₂ h₃)
  simpa only [redAdd, redMul, r16one, Fin.add_zero] using hz

theorem forwardQuartic (a x u v w m n : Int)
    (hx : x+u^2=2*w^2) (hu : u=m^2-n^2) (hv : v=m^2+n^2) (hw : w=2*m*n) :
    (a*x+1=3*u^2 ∧ (a+1)*x+1=2*v^2 ∧ (a+3)*x+1=6*w^2) ↔
      (a+3)*(m^4+n^4) - (10*a+6)*m^2*n^2 = 1 := by
  subst u; subst v; subst w; constructor <;> intro h <;> grind

theorem reflectedQuartic (a x u v w m n : Int)
    (hx : x+2*w^2=u^2) (hu : u=m^2-n^2) (hv : v=m^2+n^2) (hw : w=2*m*n) :
    (a*x+1=6*w^2 ∧ (a+2)*x+1=2*v^2 ∧ (a+3)*x+1=3*u^2) ↔
      -a*(m^4+n^4) + (10*a+24)*m^2*n^2 = 1 := by
  subst u; subst v; subst w; constructor <;> intro h <;> grind

#print axioms forwardQuartic
#print axioms reflectedQuartic
#print axioms forwardMod96
#print axioms reflectedMod96
#print axioms forwardTriangle
#print axioms reflectedTriangle
#print axioms forwardMod24
#print axioms reflectedMod24

end GapThree
