module
prelude
public import Init.Omega

@[expose] public section
namespace Erdos41.WeakAffineChart

/-- No equal sums of six pairwise distinct sites. This is the weak
    B3 condition, independent of the ordinary Sidon condition. -/
def SixFree (A : Int → Prop) : Prop :=
  ∀ p b c q d e : Int,
    A p → A b → A c → A q → A d → A e →
    p ≠ b → p ≠ c → b ≠ c → q ≠ d → q ≠ e → d ≠ e →
    p ≠ q → p ≠ d → p ≠ e →
    b ≠ q → b ≠ d → b ≠ e →
    c ≠ q → c ≠ d → c ≠ e →
    p + b + c ≠ q + d + e

/-- Two external distinct images and four distinct internal sites
    cannot give a squarefree equality. -/
theorem external_pair_no_collision
    (A B : Int → Prop) (hA : SixFree A)
    (hBA : ∀ x : Int, B x → A x)
    {p q b c d e : Int}
    (hp : A p) (hq : A q) (hpout : ¬ B p) (hqout : ¬ B q)
    (hpq : p ≠ q)
    (hb : B b) (hc : B c) (hd : B d) (he : B e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    p + b + c ≠ q + d + e := by
  have hp_ne (x : Int) (hx : B x) : p ≠ x := by
    intro h
    exact hpout (h.symm ▸ hx)
  have hq_ne (x : Int) (hx : B x) : q ≠ x := by
    intro h
    exact hqout (h.symm ▸ hx)
  exact hA p b c q d e hp (hBA b hb) (hBA c hc) hq
    (hBA d hd) (hBA e he)
    (hp_ne b hb) (hp_ne c hc) hbc (hq_ne d hd) (hq_ne e he) hde
    hpq (hp_ne d hd) (hp_ne e he)
    (Ne.symm (hq_ne b hb)) hbd hbe
    (Ne.symm (hq_ne c hc)) hcd hce

/-- The two image values may be supplied by just two assigned charts
    of the same type. No common image is allowed to be in B. -/
theorem positive_c5_forbidden
    (A B : Int → Prop) (hA : SixFree A)
    (hBA : ∀ x : Int, B x → A x)
    {a b c d e p q t : Int}
    (hp : A p) (hq : A q) (hpout : ¬ B p) (hqout : ¬ B q)
    (hpval : p = 2*a+t) (hqval : q = 2*c+t) (hac : a ≠ c)
    (hb : B b) (hc : B c) (hd : B d) (he : B e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    2*a+b ≠ c+d+e := by
  have hpq : p ≠ q := by omega
  have hn := external_pair_no_collision A B hA hBA hp hq hpout hqout
    hpq hb hc hd he hbc hbd hbe hcd hce hde
  intro h
  apply hn
  omega

theorem negative_c5_forbidden
    (A B : Int → Prop) (hA : SixFree A)
    (hBA : ∀ x : Int, B x → A x)
    {a b c d e p q t : Int}
    (hp : A p) (hq : A q) (hpout : ¬ B p) (hqout : ¬ B q)
    (hpval : p = -2*a+t) (hqval : q = -2*e+t) (hae : a ≠ e)
    (hb : B b) (hc : B c) (hd : B d) (he : B e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    2*a+b ≠ c+d+e := by
  have hpq : p ≠ q := by omega
  have hn := external_pair_no_collision A B hA hBA hp hq hpout hqout
    hpq hc hd hb he hcd (Ne.symm hbc) hce (Ne.symm hbd) hde hbe
  intro h
  apply hn
  omega

theorem positive_c30_forbidden
    (A B : Int → Prop) (hA : SixFree A)
    (hBA : ∀ x : Int, B x → A x)
    {a b c d p q t : Int}
    (hp : A p) (hq : A q) (hpout : ¬ B p) (hqout : ¬ B q)
    (hpval : p = 2*a+t) (hqval : q = 2*b+t)
    (ha : B a) (hb : B b) (hc : B c) (hd : B d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    3*a ≠ b+c+d := by
  have hpq : p ≠ q := by omega
  have hn := external_pair_no_collision A B hA hBA hp hq hpout hqout
    hpq ha hb hc hd hab hac had hbc hbd hcd
  intro h
  apply hn
  omega

theorem negative_c30_forbidden
    (A B : Int → Prop) (hA : SixFree A)
    (hBA : ∀ x : Int, B x → A x)
    {a b c d p q t : Int}
    (hp : A p) (hq : A q) (hpout : ¬ B p) (hqout : ¬ B q)
    (hpval : p = -2*a+t) (hqval : q = -2*d+t)
    (ha : B a) (hb : B b) (hc : B c) (hd : B d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    3*a ≠ b+c+d := by
  have hpq : p ≠ q := by omega
  have hn := external_pair_no_collision A B hA hBA hp hq hpout hqout
    hpq hb hc ha hd hbc (Ne.symm hab) hbd (Ne.symm hac) hcd had
  intro h
  apply hn
  omega

end Erdos41.WeakAffineChart

#print axioms Erdos41.WeakAffineChart.external_pair_no_collision
#print axioms Erdos41.WeakAffineChart.positive_c5_forbidden
#print axioms Erdos41.WeakAffineChart.negative_c5_forbidden
#print axioms Erdos41.WeakAffineChart.positive_c30_forbidden
#print axioms Erdos41.WeakAffineChart.negative_c30_forbidden
