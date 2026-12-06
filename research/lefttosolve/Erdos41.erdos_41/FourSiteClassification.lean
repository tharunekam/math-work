module
prelude
public import ThreeSiteClassification

@[expose] public section
namespace Erdos41.FourSiteObstructions
open PrefixTransplant

inductive Obstruction (A : Nat → Prop) (v1 v2 v3 v4 : Nat) : Prop where
  | minus2_minus1_plus1_plus1 (a : Nat) : A a → v4+v3+a=v1+v1+v2 → Obstruction A v1 v2 v3 v4
  | minus2_plus1_minus1_plus1 (a : Nat) : A a → v4+v2+a=v1+v1+v3 → Obstruction A v1 v2 v3 v4
  | minus1_minus2_plus1_plus1 (a : Nat) : A a → v4+v3+a=v1+v2+v2 → Obstruction A v1 v2 v3 v4
  | minus1_minus1_minus1_plus1 (a b : Nat) : A a → A b → v4+a+b=v1+v2+v3 → Obstruction A v1 v2 v3 v4
  | minus1_minus1_minus1_plus2 (a : Nat) : A a → v4+v4+a=v1+v2+v3 → Obstruction A v1 v2 v3 v4
  | minus1_minus1_plus1_plus1 (a b : Nat) : A a → A b → v4+v3+a=v1+v2+b → Obstruction A v1 v2 v3 v4
  | minus1_plus1_minus2_plus1 (a : Nat) : A a → v4+v2+a=v1+v3+v3 → Obstruction A v1 v2 v3 v4
  | minus1_plus1_minus1_plus1 (a b : Nat) : A a → A b → v4+v2+a=v1+v3+b → Obstruction A v1 v2 v3 v4
  | minus1_plus2_minus2_plus1 : v4+v2+v2=v1+v3+v3 → Obstruction A v1 v2 v3 v4
  | plus1_minus3_plus1_plus1 : v4+v3+v1=v2+v2+v2 → Obstruction A v1 v2 v3 v4
  | plus1_minus2_minus1_plus1 (a : Nat) : A a → v4+v1+a=v2+v2+v3 → Obstruction A v1 v2 v3 v4
  | plus1_minus2_minus1_plus2 : v4+v4+v1=v2+v2+v3 → Obstruction A v1 v2 v3 v4
  | plus1_minus1_minus2_plus1 (a : Nat) : A a → v4+v1+a=v2+v3+v3 → Obstruction A v1 v2 v3 v4
  | plus1_minus1_minus2_plus2 : v4+v4+v1=v2+v3+v3 → Obstruction A v1 v2 v3 v4
  | plus1_minus1_minus1_plus1 (a b : Nat) : A a → A b → v4+v1+a=v2+v3+b → Obstruction A v1 v2 v3 v4
  | plus1_plus1_minus3_plus1 : v4+v2+v1=v3+v3+v3 → Obstruction A v1 v2 v3 v4
  | plus1_plus1_minus2_plus1 (a : Nat) : A a → v4+v2+v1=v3+v3+a → Obstruction A v1 v2 v3 v4
  | plus2_minus2_minus1_plus1 : v4+v1+v1=v2+v2+v3 → Obstruction A v1 v2 v3 v4
  | plus2_minus1_minus2_plus1 : v4+v1+v1=v2+v3+v3 → Obstruction A v1 v2 v3 v4
  | plus2_minus1_minus1_plus1 (a : Nat) : A a → v4+v1+v1=v2+v3+a → Obstruction A v1 v2 v3 v4

theorem excludes {A Q : Nat → Prop} {v1 v2 v3 v4 : Nat} (B : B3 Q) (old : ∀a,A a → Q a)
    (fresh : ∀a,A a → v4≠a) (dv1 : v4≠v1) (dv2 : v4≠v2) (dv3 : v4≠v3)
    (qv1 : Q v1) (qv2 : Q v2) (qv3 : Q v3) (qv4 : Q v4) : Obstruction A v1 v2 v3 v4 → False := by
  intro ob
  cases ob with
  | minus2_minus1_plus1_plus1 a ha eq =>
    exact SevenPairObstructions.collide B v4 v3 a v1 v1 v2
      qv4 qv3 (old _ ha) qv1 qv1 qv2 dv1 dv1 dv2 eq
  | minus2_plus1_minus1_plus1 a ha eq =>
    exact SevenPairObstructions.collide B v4 v2 a v1 v1 v3
      qv4 qv2 (old _ ha) qv1 qv1 qv3 dv1 dv1 dv3 eq
  | minus1_minus2_plus1_plus1 a ha eq =>
    exact SevenPairObstructions.collide B v4 v3 a v1 v2 v2
      qv4 qv3 (old _ ha) qv1 qv2 qv2 dv1 dv2 dv2 eq
  | minus1_minus1_minus1_plus1 a b ha hb eq =>
    exact SevenPairObstructions.collide B v4 a b v1 v2 v3
      qv4 (old _ ha) (old _ hb) qv1 qv2 qv3 dv1 dv2 dv3 eq
  | minus1_minus1_minus1_plus2 a ha eq =>
    exact SevenPairObstructions.collide B v4 v4 a v1 v2 v3
      qv4 qv4 (old _ ha) qv1 qv2 qv3 dv1 dv2 dv3 eq
  | minus1_minus1_plus1_plus1 a b ha hb eq =>
    exact SevenPairObstructions.collide B v4 v3 a v1 v2 b
      qv4 qv3 (old _ ha) qv1 qv2 (old _ hb) dv1 dv2 (fresh _ hb) eq
  | minus1_plus1_minus2_plus1 a ha eq =>
    exact SevenPairObstructions.collide B v4 v2 a v1 v3 v3
      qv4 qv2 (old _ ha) qv1 qv3 qv3 dv1 dv3 dv3 eq
  | minus1_plus1_minus1_plus1 a b ha hb eq =>
    exact SevenPairObstructions.collide B v4 v2 a v1 v3 b
      qv4 qv2 (old _ ha) qv1 qv3 (old _ hb) dv1 dv3 (fresh _ hb) eq
  | minus1_plus2_minus2_plus1 eq =>
    exact SevenPairObstructions.collide B v4 v2 v2 v1 v3 v3
      qv4 qv2 qv2 qv1 qv3 qv3 dv1 dv3 dv3 eq
  | plus1_minus3_plus1_plus1 eq =>
    exact SevenPairObstructions.collide B v4 v3 v1 v2 v2 v2
      qv4 qv3 qv1 qv2 qv2 qv2 dv2 dv2 dv2 eq
  | plus1_minus2_minus1_plus1 a ha eq =>
    exact SevenPairObstructions.collide B v4 v1 a v2 v2 v3
      qv4 qv1 (old _ ha) qv2 qv2 qv3 dv2 dv2 dv3 eq
  | plus1_minus2_minus1_plus2 eq =>
    exact SevenPairObstructions.collide B v4 v4 v1 v2 v2 v3
      qv4 qv4 qv1 qv2 qv2 qv3 dv2 dv2 dv3 eq
  | plus1_minus1_minus2_plus1 a ha eq =>
    exact SevenPairObstructions.collide B v4 v1 a v2 v3 v3
      qv4 qv1 (old _ ha) qv2 qv3 qv3 dv2 dv3 dv3 eq
  | plus1_minus1_minus2_plus2 eq =>
    exact SevenPairObstructions.collide B v4 v4 v1 v2 v3 v3
      qv4 qv4 qv1 qv2 qv3 qv3 dv2 dv3 dv3 eq
  | plus1_minus1_minus1_plus1 a b ha hb eq =>
    exact SevenPairObstructions.collide B v4 v1 a v2 v3 b
      qv4 qv1 (old _ ha) qv2 qv3 (old _ hb) dv2 dv3 (fresh _ hb) eq
  | plus1_plus1_minus3_plus1 eq =>
    exact SevenPairObstructions.collide B v4 v2 v1 v3 v3 v3
      qv4 qv2 qv1 qv3 qv3 qv3 dv3 dv3 dv3 eq
  | plus1_plus1_minus2_plus1 a ha eq =>
    exact SevenPairObstructions.collide B v4 v2 v1 v3 v3 a
      qv4 qv2 qv1 qv3 qv3 (old _ ha) dv3 dv3 (fresh _ ha) eq
  | plus2_minus2_minus1_plus1 eq =>
    exact SevenPairObstructions.collide B v4 v1 v1 v2 v2 v3
      qv4 qv1 qv1 qv2 qv2 qv3 dv2 dv2 dv3 eq
  | plus2_minus1_minus2_plus1 eq =>
    exact SevenPairObstructions.collide B v4 v1 v1 v2 v3 v3
      qv4 qv1 qv1 qv2 qv3 qv3 dv2 dv3 dv3 eq
  | plus2_minus1_minus1_plus1 a ha eq =>
    exact SevenPairObstructions.collide B v4 v1 v1 v2 v3 a
      qv4 qv1 qv1 qv2 qv3 (old _ ha) dv2 dv3 (fresh _ ha) eq

end Erdos41.FourSiteObstructions

namespace Erdos41.FourSiteClassification
open PrefixTransplant
open SevenPairClassification (choose encode)

private theorem lift_minus3_plus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 a : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (below : ∀a,A a → a<v1)
    (smaller : ¬ThreeSiteObstructions.Obstruction A v2 v3 v4)
    (ha : a=v1 ∨ A a)
    (eq : v4+v3+a=v2+v2+v2) : FourSiteObstructions.Obstruction A v1 v2 v3 v4 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  have la := below a₀ ha₀
  cases ia <;> simp only [choose] at eq
  · exact False.elim (smaller (.minus3_plus1_plus1 a₀ ha₀ (by omega)))
  · exact .plus1_minus3_plus1_plus1 (by omega)

private theorem lift_minus2_minus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 a b : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (below : ∀a,A a → a<v1)
    (smaller : ¬ThreeSiteObstructions.Obstruction A v2 v3 v4)
    (ha : a=v1 ∨ A a) (hb : b=v1 ∨ A b)
    (eq : v4+a+b=v2+v2+v3) : FourSiteObstructions.Obstruction A v1 v2 v3 v4 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  obtain ⟨ib,b₀,hb₀,rfl⟩ := encode s v1 b hs hb
  have la := below a₀ ha₀
  have lb := below b₀ hb₀
  cases ia <;> cases ib <;> simp only [choose] at eq
  · exact False.elim (smaller (.minus2_minus1_plus1 a₀ b₀ ha₀ hb₀ (by omega)))
  · exact .plus1_minus2_minus1_plus1 a₀ ha₀ (by omega)
  · exact .plus1_minus2_minus1_plus1 b₀ hb₀ (by omega)
  · exact .plus2_minus2_minus1_plus1 (by omega)

private theorem lift_minus2_minus1_plus2 {A : Nat → Prop} (s v1 v2 v3 v4 a : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (below : ∀a,A a → a<v1)
    (smaller : ¬ThreeSiteObstructions.Obstruction A v2 v3 v4)
    (ha : a=v1 ∨ A a)
    (eq : v4+v4+a=v2+v2+v3) : FourSiteObstructions.Obstruction A v1 v2 v3 v4 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  have la := below a₀ ha₀
  cases ia <;> simp only [choose] at eq
  · exact False.elim (smaller (.minus2_minus1_plus2 a₀ ha₀ (by omega)))
  · exact .plus1_minus2_minus1_plus2 (by omega)

private theorem lift_minus2_plus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 a b : Nat) (hs : A s)
    (_h12 : v1<v2) (h23 : v2<v3) (h34 : v3<v4) (below : ∀a,A a → a<v1)
    (smaller : ¬ThreeSiteObstructions.Obstruction A v2 v3 v4)
    (ha : a=v1 ∨ A a) (hb : b=v1 ∨ A b)
    (eq : v4+v3+a=v2+v2+b) : FourSiteObstructions.Obstruction A v1 v2 v3 v4 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  obtain ⟨ib,b₀,hb₀,rfl⟩ := encode s v1 b hs hb
  have la := below a₀ ha₀
  have lb := below b₀ hb₀
  cases ia <;> cases ib <;> simp only [choose] at eq
  · exact False.elim (smaller (.minus2_plus1_plus1 a₀ b₀ ha₀ hb₀ (by omega)))
  · exact .minus1_minus2_plus1_plus1 a₀ ha₀ (by omega)
  · omega
  · exact False.elim (smaller (.minus2_plus1_plus1 s s hs hs (by omega)))

private theorem lift_minus1_minus2_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 a b : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (below : ∀a,A a → a<v1)
    (smaller : ¬ThreeSiteObstructions.Obstruction A v2 v3 v4)
    (ha : a=v1 ∨ A a) (hb : b=v1 ∨ A b)
    (eq : v4+a+b=v2+v3+v3) : FourSiteObstructions.Obstruction A v1 v2 v3 v4 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  obtain ⟨ib,b₀,hb₀,rfl⟩ := encode s v1 b hs hb
  have la := below a₀ ha₀
  have lb := below b₀ hb₀
  cases ia <;> cases ib <;> simp only [choose] at eq
  · exact False.elim (smaller (.minus1_minus2_plus1 a₀ b₀ ha₀ hb₀ (by omega)))
  · exact .plus1_minus1_minus2_plus1 a₀ ha₀ (by omega)
  · exact .plus1_minus1_minus2_plus1 b₀ hb₀ (by omega)
  · exact .plus2_minus1_minus2_plus1 (by omega)

private theorem lift_minus1_minus2_plus2 {A : Nat → Prop} (s v1 v2 v3 v4 a : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (below : ∀a,A a → a<v1)
    (smaller : ¬ThreeSiteObstructions.Obstruction A v2 v3 v4)
    (ha : a=v1 ∨ A a)
    (eq : v4+v4+a=v2+v3+v3) : FourSiteObstructions.Obstruction A v1 v2 v3 v4 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  have la := below a₀ ha₀
  cases ia <;> simp only [choose] at eq
  · exact False.elim (smaller (.minus1_minus2_plus2 a₀ ha₀ (by omega)))
  · exact .plus1_minus1_minus2_plus2 (by omega)

private theorem lift_minus1_minus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 a b c : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (below : ∀a,A a → a<v1)
    (smaller : ¬ThreeSiteObstructions.Obstruction A v2 v3 v4)
    (ha : a=v1 ∨ A a) (hb : b=v1 ∨ A b) (hc : c=v1 ∨ A c)
    (eq : v4+a+b=v2+v3+c) : FourSiteObstructions.Obstruction A v1 v2 v3 v4 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  obtain ⟨ib,b₀,hb₀,rfl⟩ := encode s v1 b hs hb
  obtain ⟨ic,c₀,hc₀,rfl⟩ := encode s v1 c hs hc
  have la := below a₀ ha₀
  have lb := below b₀ hb₀
  have lc := below c₀ hc₀
  cases ia <;> cases ib <;> cases ic <;> simp only [choose] at eq
  · exact False.elim (smaller (.minus1_minus1_plus1 a₀ b₀ c₀ ha₀ hb₀ hc₀ (by omega)))
  · exact .minus1_minus1_minus1_plus1 a₀ b₀ ha₀ hb₀ (by omega)
  · exact .plus1_minus1_minus1_plus1 a₀ c₀ ha₀ hc₀ (by omega)
  · exact False.elim (smaller (.minus1_minus1_plus1 a₀ s s ha₀ hs hs (by omega)))
  · exact .plus1_minus1_minus1_plus1 b₀ c₀ hb₀ hc₀ (by omega)
  · exact False.elim (smaller (.minus1_minus1_plus1 s b₀ s hs hb₀ hs (by omega)))
  · exact .plus2_minus1_minus1_plus1 c₀ hc₀ (by omega)
  · exact .plus1_minus1_minus1_plus1 s s hs hs (by omega)

private theorem lift_minus1_minus1_plus2 {A : Nat → Prop} (s v1 v2 v3 v4 a b : Nat) (hs : A s)
    (_h12 : v1<v2) (h23 : v2<v3) (h34 : v3<v4) (below : ∀a,A a → a<v1)
    (smaller : ¬ThreeSiteObstructions.Obstruction A v2 v3 v4)
    (ha : a=v1 ∨ A a) (hb : b=v1 ∨ A b)
    (eq : v4+v4+a=v2+v3+b) : FourSiteObstructions.Obstruction A v1 v2 v3 v4 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  obtain ⟨ib,b₀,hb₀,rfl⟩ := encode s v1 b hs hb
  have la := below a₀ ha₀
  have lb := below b₀ hb₀
  cases ia <;> cases ib <;> simp only [choose] at eq
  · exact False.elim (smaller (.minus1_minus1_plus2 a₀ b₀ ha₀ hb₀ (by omega)))
  · exact .minus1_minus1_minus1_plus2 a₀ ha₀ (by omega)
  · omega
  · exact False.elim (smaller (.minus1_minus1_plus2 s s hs hs (by omega)))

private theorem lift_minus1_plus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 a b c : Nat) (hs : A s)
    (h12 : v1<v2) (h23 : v2<v3) (h34 : v3<v4) (below : ∀a,A a → a<v1)
    (smaller : ¬ThreeSiteObstructions.Obstruction A v2 v3 v4)
    (ha : a=v1 ∨ A a) (hb : b=v1 ∨ A b) (hc : c=v1 ∨ A c)
    (eq : v4+v3+a=v2+b+c) : FourSiteObstructions.Obstruction A v1 v2 v3 v4 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  obtain ⟨ib,b₀,hb₀,rfl⟩ := encode s v1 b hs hb
  obtain ⟨ic,c₀,hc₀,rfl⟩ := encode s v1 c hs hc
  have la := below a₀ ha₀
  have lb := below b₀ hb₀
  have lc := below c₀ hc₀
  cases ia <;> cases ib <;> cases ic <;> simp only [choose] at eq
  · exact False.elim (smaller (.minus1_plus1_plus1 a₀ b₀ c₀ ha₀ hb₀ hc₀ (by omega)))
  · exact .minus1_minus1_plus1_plus1 a₀ b₀ ha₀ hb₀ (by omega)
  · exact .minus1_minus1_plus1_plus1 a₀ c₀ ha₀ hc₀ (by omega)
  · exact .minus2_minus1_plus1_plus1 a₀ ha₀ (by omega)
  · omega
  · exact False.elim (smaller (.minus1_plus1_plus1 s b₀ s hs hb₀ hs (by omega)))
  · exact False.elim (smaller (.minus1_plus1_plus1 s s c₀ hs hs hc₀ (by omega)))
  · exact .minus1_minus1_plus1_plus1 s s hs hs (by omega)

private theorem lift_plus1_minus3_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 a : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (below : ∀a,A a → a<v1)
    (smaller : ¬ThreeSiteObstructions.Obstruction A v2 v3 v4)
    (ha : a=v1 ∨ A a)
    (eq : v4+v2+a=v3+v3+v3) : FourSiteObstructions.Obstruction A v1 v2 v3 v4 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  have la := below a₀ ha₀
  cases ia <;> simp only [choose] at eq
  · exact False.elim (smaller (.plus1_minus3_plus1 a₀ ha₀ (by omega)))
  · exact .plus1_plus1_minus3_plus1 (by omega)

private theorem lift_plus1_minus3_plus2 {A : Nat → Prop} (s v1 v2 v3 v4 : Nat) (_hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_below : ∀a,A a → a<v1)
    (smaller : ¬ThreeSiteObstructions.Obstruction A v2 v3 v4)

    (eq : v4+v4+v2=v3+v3+v3) : FourSiteObstructions.Obstruction A v1 v2 v3 v4 := by
  exact False.elim (smaller (.plus1_minus3_plus2 (by omega)))

private theorem lift_plus1_minus2_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 a b : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (below : ∀a,A a → a<v1)
    (smaller : ¬ThreeSiteObstructions.Obstruction A v2 v3 v4)
    (ha : a=v1 ∨ A a) (hb : b=v1 ∨ A b)
    (eq : v4+v2+a=v3+v3+b) : FourSiteObstructions.Obstruction A v1 v2 v3 v4 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  obtain ⟨ib,b₀,hb₀,rfl⟩ := encode s v1 b hs hb
  have la := below a₀ ha₀
  have lb := below b₀ hb₀
  cases ia <;> cases ib <;> simp only [choose] at eq
  · exact False.elim (smaller (.plus1_minus2_plus1 a₀ b₀ ha₀ hb₀ (by omega)))
  · exact .minus1_plus1_minus2_plus1 a₀ ha₀ (by omega)
  · exact .plus1_plus1_minus2_plus1 b₀ hb₀ (by omega)
  · exact False.elim (smaller (.plus1_minus2_plus1 s s hs hs (by omega)))

private theorem lift_plus1_minus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 a b c : Nat) (hs : A s)
    (h12 : v1<v2) (_h23 : v2<v3) (h34 : v3<v4) (below : ∀a,A a → a<v1)
    (smaller : ¬ThreeSiteObstructions.Obstruction A v2 v3 v4)
    (ha : a=v1 ∨ A a) (hb : b=v1 ∨ A b) (hc : c=v1 ∨ A c)
    (eq : v4+v2+a=v3+b+c) : FourSiteObstructions.Obstruction A v1 v2 v3 v4 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  obtain ⟨ib,b₀,hb₀,rfl⟩ := encode s v1 b hs hb
  obtain ⟨ic,c₀,hc₀,rfl⟩ := encode s v1 c hs hc
  have la := below a₀ ha₀
  have lb := below b₀ hb₀
  have lc := below c₀ hc₀
  cases ia <;> cases ib <;> cases ic <;> simp only [choose] at eq
  · exact False.elim (smaller (.plus1_minus1_plus1 a₀ b₀ c₀ ha₀ hb₀ hc₀ (by omega)))
  · exact .minus1_plus1_minus1_plus1 a₀ b₀ ha₀ hb₀ (by omega)
  · exact .minus1_plus1_minus1_plus1 a₀ c₀ ha₀ hc₀ (by omega)
  · exact .minus2_plus1_minus1_plus1 a₀ ha₀ (by omega)
  · omega
  · exact False.elim (smaller (.plus1_minus1_plus1 s b₀ s hs hb₀ hs (by omega)))
  · exact False.elim (smaller (.plus1_minus1_plus1 s s c₀ hs hs hc₀ (by omega)))
  · exact .minus1_plus1_minus1_plus1 s s hs hs (by omega)

private theorem lift_plus2_minus3_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 : Nat) (_hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_below : ∀a,A a → a<v1)
    (smaller : ¬ThreeSiteObstructions.Obstruction A v2 v3 v4)

    (eq : v4+v2+v2=v3+v3+v3) : FourSiteObstructions.Obstruction A v1 v2 v3 v4 := by
  exact False.elim (smaller (.plus2_minus3_plus1 (by omega)))

private theorem lift_plus2_minus2_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 a : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (below : ∀a,A a → a<v1)
    (smaller : ¬ThreeSiteObstructions.Obstruction A v2 v3 v4)
    (ha : a=v1 ∨ A a)
    (eq : v4+v2+v2=v3+v3+a) : FourSiteObstructions.Obstruction A v1 v2 v3 v4 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  have la := below a₀ ha₀
  cases ia <;> simp only [choose] at eq
  · exact False.elim (smaller (.plus2_minus2_plus1 a₀ ha₀ (by omega)))
  · exact .minus1_plus2_minus2_plus1 (by omega)

/-- Each maximal proper subextension is B3. Under these hypotheses, the
explicit signed profiles are necessary and sufficient for joint failure. -/
theorem iff_no_obstruction (row : List Nat) (s v1 v2 v3 v4 : Nat) (hs : s∈row)
    (below : ∀a∈row,a<v1) (h12 : v1<v2) (h23 : v2<v3) (h34 : v3<v4)
    (omit4 : B3 (fun a => a∈v3::v2::v1::row))
    (omit3 : B3 (fun a => a∈v4::v2::v1::row))
    (omit2 : B3 (fun a => a∈v4::v3::v1::row))
    (omit1 : B3 (fun a => a∈v4::v3::v2::row)) :
    B3 (fun a => a∈v4::v3::v2::v1::row) ↔ ¬FourSiteObstructions.Obstruction (fun a => a∈row) v1 v2 v3 v4 := by
  constructor
  · intro full ob
    exact FourSiteObstructions.excludes full (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h)))))
      (fun a ha => Nat.ne_of_gt ((Nat.lt_trans (below a ha) ((Nat.lt_trans ((Nat.lt_trans (h12) h23)) h34)))))
      (Nat.ne_of_gt ((Nat.lt_trans ((Nat.lt_trans (h12) h23)) h34))) (Nat.ne_of_gt ((Nat.lt_trans (h23) h34))) (Nat.ne_of_gt (h34))
      (by simp) (by simp) (by simp) (by simp) ob
  · intro clean
    have older : ∀a∈v1::row,a<v2 := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact h12
      · exact (Nat.lt_trans (below a ha) h12)
    have smaller : ¬ThreeSiteObstructions.Obstruction (fun a => a∈row) v2 v3 v4 :=
      ThreeSiteObstructions.excludes omit1 (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h))))
        (fun a ha => Nat.ne_of_gt ((Nat.lt_trans (below a ha) ((Nat.lt_trans ((Nat.lt_trans (h12) h23)) h34)))))
        (Nat.ne_of_gt ((Nat.lt_trans (h23) h34))) (Nat.ne_of_gt (h34))
        (by simp) (by simp) (by simp)
    apply (ThreeSiteClassification.iff_no_obstruction (v1::row) v1 v2 v3 v4 (by simp)
      older h23 h34 omit4 omit3 omit2).mpr
    intro ob
    apply clean
    cases ob with
    | minus3_plus1_plus1 a ha eq =>
      exact lift_minus3_plus1_plus1 s v1 v2 v3 v4 a hs h12 h23 h34 below smaller
        (List.mem_cons.mp ha) eq
    | minus2_minus1_plus1 a b ha hb eq =>
      exact lift_minus2_minus1_plus1 s v1 v2 v3 v4 a b hs h12 h23 h34 below smaller
        (List.mem_cons.mp ha) (List.mem_cons.mp hb) eq
    | minus2_minus1_plus2 a ha eq =>
      exact lift_minus2_minus1_plus2 s v1 v2 v3 v4 a hs h12 h23 h34 below smaller
        (List.mem_cons.mp ha) eq
    | minus2_plus1_plus1 a b ha hb eq =>
      exact lift_minus2_plus1_plus1 s v1 v2 v3 v4 a b hs h12 h23 h34 below smaller
        (List.mem_cons.mp ha) (List.mem_cons.mp hb) eq
    | minus1_minus2_plus1 a b ha hb eq =>
      exact lift_minus1_minus2_plus1 s v1 v2 v3 v4 a b hs h12 h23 h34 below smaller
        (List.mem_cons.mp ha) (List.mem_cons.mp hb) eq
    | minus1_minus2_plus2 a ha eq =>
      exact lift_minus1_minus2_plus2 s v1 v2 v3 v4 a hs h12 h23 h34 below smaller
        (List.mem_cons.mp ha) eq
    | minus1_minus1_plus1 a b c ha hb hc eq =>
      exact lift_minus1_minus1_plus1 s v1 v2 v3 v4 a b c hs h12 h23 h34 below smaller
        (List.mem_cons.mp ha) (List.mem_cons.mp hb) (List.mem_cons.mp hc) eq
    | minus1_minus1_plus2 a b ha hb eq =>
      exact lift_minus1_minus1_plus2 s v1 v2 v3 v4 a b hs h12 h23 h34 below smaller
        (List.mem_cons.mp ha) (List.mem_cons.mp hb) eq
    | minus1_plus1_plus1 a b c ha hb hc eq =>
      exact lift_minus1_plus1_plus1 s v1 v2 v3 v4 a b c hs h12 h23 h34 below smaller
        (List.mem_cons.mp ha) (List.mem_cons.mp hb) (List.mem_cons.mp hc) eq
    | plus1_minus3_plus1 a ha eq =>
      exact lift_plus1_minus3_plus1 s v1 v2 v3 v4 a hs h12 h23 h34 below smaller
        (List.mem_cons.mp ha) eq
    | plus1_minus3_plus2 eq =>
      exact lift_plus1_minus3_plus2 s v1 v2 v3 v4 hs h12 h23 h34 below smaller
         eq
    | plus1_minus2_plus1 a b ha hb eq =>
      exact lift_plus1_minus2_plus1 s v1 v2 v3 v4 a b hs h12 h23 h34 below smaller
        (List.mem_cons.mp ha) (List.mem_cons.mp hb) eq
    | plus1_minus1_plus1 a b c ha hb hc eq =>
      exact lift_plus1_minus1_plus1 s v1 v2 v3 v4 a b c hs h12 h23 h34 below smaller
        (List.mem_cons.mp ha) (List.mem_cons.mp hb) (List.mem_cons.mp hc) eq
    | plus2_minus3_plus1 eq =>
      exact lift_plus2_minus3_plus1 s v1 v2 v3 v4 hs h12 h23 h34 below smaller
         eq
    | plus2_minus2_plus1 a ha eq =>
      exact lift_plus2_minus2_plus1 s v1 v2 v3 v4 a hs h12 h23 h34 below smaller
        (List.mem_cons.mp ha) eq

end Erdos41.FourSiteClassification
#print axioms Erdos41.FourSiteObstructions.excludes
#print axioms Erdos41.FourSiteClassification.iff_no_obstruction
