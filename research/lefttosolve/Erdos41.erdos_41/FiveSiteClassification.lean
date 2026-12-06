module
prelude
public import FourSiteClassification

@[expose] public section
namespace Erdos41.FiveSiteObstructions
open PrefixTransplant

inductive Obstruction (A : Nat → Prop) (v1 v2 v3 v4 v5 : Nat) : Prop where
  | minus1_minus1_minus1_plus1_plus1 (a : Nat) : A a → v5+v4+a=v1+v2+v3 → Obstruction A v1 v2 v3 v4 v5
  | minus1_minus1_plus1_minus1_plus1 (a : Nat) : A a → v5+v3+a=v1+v2+v4 → Obstruction A v1 v2 v3 v4 v5
  | minus1_plus1_minus1_minus1_plus1 (a : Nat) : A a → v5+v2+a=v1+v3+v4 → Obstruction A v1 v2 v3 v4 v5
  | minus1_plus1_plus1_minus2_plus1 : v5+v3+v2=v1+v4+v4 → Obstruction A v1 v2 v3 v4 v5
  | minus1_plus2_minus1_minus1_plus1 : v5+v2+v2=v1+v3+v4 → Obstruction A v1 v2 v3 v4 v5
  | plus1_minus2_minus1_plus1_plus1 : v5+v4+v1=v2+v2+v3 → Obstruction A v1 v2 v3 v4 v5
  | plus1_minus2_plus1_minus1_plus1 : v5+v3+v1=v2+v2+v4 → Obstruction A v1 v2 v3 v4 v5
  | plus1_minus1_minus2_plus1_plus1 : v5+v4+v1=v2+v3+v3 → Obstruction A v1 v2 v3 v4 v5
  | plus1_minus1_minus1_minus1_plus1 (a : Nat) : A a → v5+v1+a=v2+v3+v4 → Obstruction A v1 v2 v3 v4 v5
  | plus1_minus1_minus1_minus1_plus2 : v5+v5+v1=v2+v3+v4 → Obstruction A v1 v2 v3 v4 v5
  | plus1_minus1_plus1_minus2_plus1 : v5+v3+v1=v2+v4+v4 → Obstruction A v1 v2 v3 v4 v5
  | plus1_plus1_minus2_minus1_plus1 : v5+v2+v1=v3+v3+v4 → Obstruction A v1 v2 v3 v4 v5
  | plus1_plus1_minus1_minus2_plus1 : v5+v2+v1=v3+v4+v4 → Obstruction A v1 v2 v3 v4 v5
  | plus1_plus1_minus1_minus1_plus1 (a : Nat) : A a → v5+v2+v1=v3+v4+a → Obstruction A v1 v2 v3 v4 v5
  | plus2_minus1_minus1_minus1_plus1 : v5+v1+v1=v2+v3+v4 → Obstruction A v1 v2 v3 v4 v5

theorem excludes {A Q : Nat → Prop} {v1 v2 v3 v4 v5 : Nat} (B : B3 Q) (old : ∀a,A a → Q a)
    (fresh : ∀a,A a → v5≠a) (dv1 : v5≠v1) (dv2 : v5≠v2) (dv3 : v5≠v3) (dv4 : v5≠v4)
    (qv1 : Q v1) (qv2 : Q v2) (qv3 : Q v3) (qv4 : Q v4) (qv5 : Q v5) : Obstruction A v1 v2 v3 v4 v5 → False := by
  intro ob
  cases ob with
  | minus1_minus1_minus1_plus1_plus1 a ha eq =>
    exact SevenPairObstructions.collide B v5 v4 a v1 v2 v3
      qv5 qv4 (old _ ha) qv1 qv2 qv3 dv1 dv2 dv3 eq
  | minus1_minus1_plus1_minus1_plus1 a ha eq =>
    exact SevenPairObstructions.collide B v5 v3 a v1 v2 v4
      qv5 qv3 (old _ ha) qv1 qv2 qv4 dv1 dv2 dv4 eq
  | minus1_plus1_minus1_minus1_plus1 a ha eq =>
    exact SevenPairObstructions.collide B v5 v2 a v1 v3 v4
      qv5 qv2 (old _ ha) qv1 qv3 qv4 dv1 dv3 dv4 eq
  | minus1_plus1_plus1_minus2_plus1 eq =>
    exact SevenPairObstructions.collide B v5 v3 v2 v1 v4 v4
      qv5 qv3 qv2 qv1 qv4 qv4 dv1 dv4 dv4 eq
  | minus1_plus2_minus1_minus1_plus1 eq =>
    exact SevenPairObstructions.collide B v5 v2 v2 v1 v3 v4
      qv5 qv2 qv2 qv1 qv3 qv4 dv1 dv3 dv4 eq
  | plus1_minus2_minus1_plus1_plus1 eq =>
    exact SevenPairObstructions.collide B v5 v4 v1 v2 v2 v3
      qv5 qv4 qv1 qv2 qv2 qv3 dv2 dv2 dv3 eq
  | plus1_minus2_plus1_minus1_plus1 eq =>
    exact SevenPairObstructions.collide B v5 v3 v1 v2 v2 v4
      qv5 qv3 qv1 qv2 qv2 qv4 dv2 dv2 dv4 eq
  | plus1_minus1_minus2_plus1_plus1 eq =>
    exact SevenPairObstructions.collide B v5 v4 v1 v2 v3 v3
      qv5 qv4 qv1 qv2 qv3 qv3 dv2 dv3 dv3 eq
  | plus1_minus1_minus1_minus1_plus1 a ha eq =>
    exact SevenPairObstructions.collide B v5 v1 a v2 v3 v4
      qv5 qv1 (old _ ha) qv2 qv3 qv4 dv2 dv3 dv4 eq
  | plus1_minus1_minus1_minus1_plus2 eq =>
    exact SevenPairObstructions.collide B v5 v5 v1 v2 v3 v4
      qv5 qv5 qv1 qv2 qv3 qv4 dv2 dv3 dv4 eq
  | plus1_minus1_plus1_minus2_plus1 eq =>
    exact SevenPairObstructions.collide B v5 v3 v1 v2 v4 v4
      qv5 qv3 qv1 qv2 qv4 qv4 dv2 dv4 dv4 eq
  | plus1_plus1_minus2_minus1_plus1 eq =>
    exact SevenPairObstructions.collide B v5 v2 v1 v3 v3 v4
      qv5 qv2 qv1 qv3 qv3 qv4 dv3 dv3 dv4 eq
  | plus1_plus1_minus1_minus2_plus1 eq =>
    exact SevenPairObstructions.collide B v5 v2 v1 v3 v4 v4
      qv5 qv2 qv1 qv3 qv4 qv4 dv3 dv4 dv4 eq
  | plus1_plus1_minus1_minus1_plus1 a ha eq =>
    exact SevenPairObstructions.collide B v5 v2 v1 v3 v4 a
      qv5 qv2 qv1 qv3 qv4 (old _ ha) dv3 dv4 (fresh _ ha) eq
  | plus2_minus1_minus1_minus1_plus1 eq =>
    exact SevenPairObstructions.collide B v5 v1 v1 v2 v3 v4
      qv5 qv1 qv1 qv2 qv3 qv4 dv2 dv3 dv4 eq

end Erdos41.FiveSiteObstructions

namespace Erdos41.FiveSiteClassification
open PrefixTransplant
open SevenPairClassification (choose encode)

private theorem lift_minus2_minus1_plus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 a : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (below : ∀a,A a → a<v1)
    (smaller : ¬FourSiteObstructions.Obstruction A v2 v3 v4 v5)
    (ha : a=v1 ∨ A a)
    (eq : v5+v4+a=v2+v2+v3) : FiveSiteObstructions.Obstruction A v1 v2 v3 v4 v5 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  have la := below a₀ ha₀
  cases ia <;> simp only [choose] at eq
  · exact False.elim (smaller (.minus2_minus1_plus1_plus1 a₀ ha₀ (by omega)))
  · exact .plus1_minus2_minus1_plus1_plus1 (by omega)

private theorem lift_minus2_plus1_minus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 a : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (below : ∀a,A a → a<v1)
    (smaller : ¬FourSiteObstructions.Obstruction A v2 v3 v4 v5)
    (ha : a=v1 ∨ A a)
    (eq : v5+v3+a=v2+v2+v4) : FiveSiteObstructions.Obstruction A v1 v2 v3 v4 v5 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  have la := below a₀ ha₀
  cases ia <;> simp only [choose] at eq
  · exact False.elim (smaller (.minus2_plus1_minus1_plus1 a₀ ha₀ (by omega)))
  · exact .plus1_minus2_plus1_minus1_plus1 (by omega)

private theorem lift_minus1_minus2_plus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 a : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (below : ∀a,A a → a<v1)
    (smaller : ¬FourSiteObstructions.Obstruction A v2 v3 v4 v5)
    (ha : a=v1 ∨ A a)
    (eq : v5+v4+a=v2+v3+v3) : FiveSiteObstructions.Obstruction A v1 v2 v3 v4 v5 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  have la := below a₀ ha₀
  cases ia <;> simp only [choose] at eq
  · exact False.elim (smaller (.minus1_minus2_plus1_plus1 a₀ ha₀ (by omega)))
  · exact .plus1_minus1_minus2_plus1_plus1 (by omega)

private theorem lift_minus1_minus1_minus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 a b : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (below : ∀a,A a → a<v1)
    (smaller : ¬FourSiteObstructions.Obstruction A v2 v3 v4 v5)
    (ha : a=v1 ∨ A a) (hb : b=v1 ∨ A b)
    (eq : v5+a+b=v2+v3+v4) : FiveSiteObstructions.Obstruction A v1 v2 v3 v4 v5 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  obtain ⟨ib,b₀,hb₀,rfl⟩ := encode s v1 b hs hb
  have la := below a₀ ha₀
  have lb := below b₀ hb₀
  cases ia <;> cases ib <;> simp only [choose] at eq
  · exact False.elim (smaller (.minus1_minus1_minus1_plus1 a₀ b₀ ha₀ hb₀ (by omega)))
  · exact .plus1_minus1_minus1_minus1_plus1 a₀ ha₀ (by omega)
  · exact .plus1_minus1_minus1_minus1_plus1 b₀ hb₀ (by omega)
  · exact .plus2_minus1_minus1_minus1_plus1 (by omega)

private theorem lift_minus1_minus1_minus1_plus2 {A : Nat → Prop} (s v1 v2 v3 v4 v5 a : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (below : ∀a,A a → a<v1)
    (smaller : ¬FourSiteObstructions.Obstruction A v2 v3 v4 v5)
    (ha : a=v1 ∨ A a)
    (eq : v5+v5+a=v2+v3+v4) : FiveSiteObstructions.Obstruction A v1 v2 v3 v4 v5 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  have la := below a₀ ha₀
  cases ia <;> simp only [choose] at eq
  · exact False.elim (smaller (.minus1_minus1_minus1_plus2 a₀ ha₀ (by omega)))
  · exact .plus1_minus1_minus1_minus1_plus2 (by omega)

private theorem lift_minus1_minus1_plus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 a b : Nat) (hs : A s)
    (_h12 : v1<v2) (h23 : v2<v3) (h34 : v3<v4) (h45 : v4<v5) (below : ∀a,A a → a<v1)
    (smaller : ¬FourSiteObstructions.Obstruction A v2 v3 v4 v5)
    (ha : a=v1 ∨ A a) (hb : b=v1 ∨ A b)
    (eq : v5+v4+a=v2+v3+b) : FiveSiteObstructions.Obstruction A v1 v2 v3 v4 v5 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  obtain ⟨ib,b₀,hb₀,rfl⟩ := encode s v1 b hs hb
  have la := below a₀ ha₀
  have lb := below b₀ hb₀
  cases ia <;> cases ib <;> simp only [choose] at eq
  · exact False.elim (smaller (.minus1_minus1_plus1_plus1 a₀ b₀ ha₀ hb₀ (by omega)))
  · exact .minus1_minus1_minus1_plus1_plus1 a₀ ha₀ (by omega)
  · omega
  · exact False.elim (smaller (.minus1_minus1_plus1_plus1 s s hs hs (by omega)))

private theorem lift_minus1_plus1_minus2_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 a : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (below : ∀a,A a → a<v1)
    (smaller : ¬FourSiteObstructions.Obstruction A v2 v3 v4 v5)
    (ha : a=v1 ∨ A a)
    (eq : v5+v3+a=v2+v4+v4) : FiveSiteObstructions.Obstruction A v1 v2 v3 v4 v5 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  have la := below a₀ ha₀
  cases ia <;> simp only [choose] at eq
  · exact False.elim (smaller (.minus1_plus1_minus2_plus1 a₀ ha₀ (by omega)))
  · exact .plus1_minus1_plus1_minus2_plus1 (by omega)

private theorem lift_minus1_plus1_minus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 a b : Nat) (hs : A s)
    (_h12 : v1<v2) (h23 : v2<v3) (_h34 : v3<v4) (h45 : v4<v5) (below : ∀a,A a → a<v1)
    (smaller : ¬FourSiteObstructions.Obstruction A v2 v3 v4 v5)
    (ha : a=v1 ∨ A a) (hb : b=v1 ∨ A b)
    (eq : v5+v3+a=v2+v4+b) : FiveSiteObstructions.Obstruction A v1 v2 v3 v4 v5 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  obtain ⟨ib,b₀,hb₀,rfl⟩ := encode s v1 b hs hb
  have la := below a₀ ha₀
  have lb := below b₀ hb₀
  cases ia <;> cases ib <;> simp only [choose] at eq
  · exact False.elim (smaller (.minus1_plus1_minus1_plus1 a₀ b₀ ha₀ hb₀ (by omega)))
  · exact .minus1_minus1_plus1_minus1_plus1 a₀ ha₀ (by omega)
  · omega
  · exact False.elim (smaller (.minus1_plus1_minus1_plus1 s s hs hs (by omega)))

private theorem lift_minus1_plus2_minus2_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 : Nat) (_hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_below : ∀a,A a → a<v1)
    (smaller : ¬FourSiteObstructions.Obstruction A v2 v3 v4 v5)

    (eq : v5+v3+v3=v2+v4+v4) : FiveSiteObstructions.Obstruction A v1 v2 v3 v4 v5 := by
  exact False.elim (smaller (.minus1_plus2_minus2_plus1 (by omega)))

private theorem lift_plus1_minus3_plus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 : Nat) (_hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_below : ∀a,A a → a<v1)
    (smaller : ¬FourSiteObstructions.Obstruction A v2 v3 v4 v5)

    (eq : v5+v4+v2=v3+v3+v3) : FiveSiteObstructions.Obstruction A v1 v2 v3 v4 v5 := by
  exact False.elim (smaller (.plus1_minus3_plus1_plus1 (by omega)))

private theorem lift_plus1_minus2_minus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 a : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (below : ∀a,A a → a<v1)
    (smaller : ¬FourSiteObstructions.Obstruction A v2 v3 v4 v5)
    (ha : a=v1 ∨ A a)
    (eq : v5+v2+a=v3+v3+v4) : FiveSiteObstructions.Obstruction A v1 v2 v3 v4 v5 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  have la := below a₀ ha₀
  cases ia <;> simp only [choose] at eq
  · exact False.elim (smaller (.plus1_minus2_minus1_plus1 a₀ ha₀ (by omega)))
  · exact .plus1_plus1_minus2_minus1_plus1 (by omega)

private theorem lift_plus1_minus2_minus1_plus2 {A : Nat → Prop} (s v1 v2 v3 v4 v5 : Nat) (_hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_below : ∀a,A a → a<v1)
    (smaller : ¬FourSiteObstructions.Obstruction A v2 v3 v4 v5)

    (eq : v5+v5+v2=v3+v3+v4) : FiveSiteObstructions.Obstruction A v1 v2 v3 v4 v5 := by
  exact False.elim (smaller (.plus1_minus2_minus1_plus2 (by omega)))

private theorem lift_plus1_minus1_minus2_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 a : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (below : ∀a,A a → a<v1)
    (smaller : ¬FourSiteObstructions.Obstruction A v2 v3 v4 v5)
    (ha : a=v1 ∨ A a)
    (eq : v5+v2+a=v3+v4+v4) : FiveSiteObstructions.Obstruction A v1 v2 v3 v4 v5 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  have la := below a₀ ha₀
  cases ia <;> simp only [choose] at eq
  · exact False.elim (smaller (.plus1_minus1_minus2_plus1 a₀ ha₀ (by omega)))
  · exact .plus1_plus1_minus1_minus2_plus1 (by omega)

private theorem lift_plus1_minus1_minus2_plus2 {A : Nat → Prop} (s v1 v2 v3 v4 v5 : Nat) (_hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_below : ∀a,A a → a<v1)
    (smaller : ¬FourSiteObstructions.Obstruction A v2 v3 v4 v5)

    (eq : v5+v5+v2=v3+v4+v4) : FiveSiteObstructions.Obstruction A v1 v2 v3 v4 v5 := by
  exact False.elim (smaller (.plus1_minus1_minus2_plus2 (by omega)))

private theorem lift_plus1_minus1_minus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 a b : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (below : ∀a,A a → a<v1)
    (smaller : ¬FourSiteObstructions.Obstruction A v2 v3 v4 v5)
    (ha : a=v1 ∨ A a) (hb : b=v1 ∨ A b)
    (eq : v5+v2+a=v3+v4+b) : FiveSiteObstructions.Obstruction A v1 v2 v3 v4 v5 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  obtain ⟨ib,b₀,hb₀,rfl⟩ := encode s v1 b hs hb
  have la := below a₀ ha₀
  have lb := below b₀ hb₀
  cases ia <;> cases ib <;> simp only [choose] at eq
  · exact False.elim (smaller (.plus1_minus1_minus1_plus1 a₀ b₀ ha₀ hb₀ (by omega)))
  · exact .minus1_plus1_minus1_minus1_plus1 a₀ ha₀ (by omega)
  · exact .plus1_plus1_minus1_minus1_plus1 b₀ hb₀ (by omega)
  · exact False.elim (smaller (.plus1_minus1_minus1_plus1 s s hs hs (by omega)))

private theorem lift_plus1_plus1_minus3_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 : Nat) (_hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_below : ∀a,A a → a<v1)
    (smaller : ¬FourSiteObstructions.Obstruction A v2 v3 v4 v5)

    (eq : v5+v3+v2=v4+v4+v4) : FiveSiteObstructions.Obstruction A v1 v2 v3 v4 v5 := by
  exact False.elim (smaller (.plus1_plus1_minus3_plus1 (by omega)))

private theorem lift_plus1_plus1_minus2_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 a : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (below : ∀a,A a → a<v1)
    (smaller : ¬FourSiteObstructions.Obstruction A v2 v3 v4 v5)
    (ha : a=v1 ∨ A a)
    (eq : v5+v3+v2=v4+v4+a) : FiveSiteObstructions.Obstruction A v1 v2 v3 v4 v5 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  have la := below a₀ ha₀
  cases ia <;> simp only [choose] at eq
  · exact False.elim (smaller (.plus1_plus1_minus2_plus1 a₀ ha₀ (by omega)))
  · exact .minus1_plus1_plus1_minus2_plus1 (by omega)

private theorem lift_plus2_minus2_minus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 : Nat) (_hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_below : ∀a,A a → a<v1)
    (smaller : ¬FourSiteObstructions.Obstruction A v2 v3 v4 v5)

    (eq : v5+v2+v2=v3+v3+v4) : FiveSiteObstructions.Obstruction A v1 v2 v3 v4 v5 := by
  exact False.elim (smaller (.plus2_minus2_minus1_plus1 (by omega)))

private theorem lift_plus2_minus1_minus2_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 : Nat) (_hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_below : ∀a,A a → a<v1)
    (smaller : ¬FourSiteObstructions.Obstruction A v2 v3 v4 v5)

    (eq : v5+v2+v2=v3+v4+v4) : FiveSiteObstructions.Obstruction A v1 v2 v3 v4 v5 := by
  exact False.elim (smaller (.plus2_minus1_minus2_plus1 (by omega)))

private theorem lift_plus2_minus1_minus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 a : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (below : ∀a,A a → a<v1)
    (smaller : ¬FourSiteObstructions.Obstruction A v2 v3 v4 v5)
    (ha : a=v1 ∨ A a)
    (eq : v5+v2+v2=v3+v4+a) : FiveSiteObstructions.Obstruction A v1 v2 v3 v4 v5 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  have la := below a₀ ha₀
  cases ia <;> simp only [choose] at eq
  · exact False.elim (smaller (.plus2_minus1_minus1_plus1 a₀ ha₀ (by omega)))
  · exact .minus1_plus2_minus1_minus1_plus1 (by omega)

/-- Each maximal proper subextension is B3. Under these hypotheses, the
explicit signed profiles are necessary and sufficient for joint failure. -/
theorem iff_no_obstruction (row : List Nat) (s v1 v2 v3 v4 v5 : Nat) (hs : s∈row)
    (below : ∀a∈row,a<v1) (h12 : v1<v2) (h23 : v2<v3) (h34 : v3<v4) (h45 : v4<v5)
    (omit5 : B3 (fun a => a∈v4::v3::v2::v1::row))
    (omit4 : B3 (fun a => a∈v5::v3::v2::v1::row))
    (omit3 : B3 (fun a => a∈v5::v4::v2::v1::row))
    (omit2 : B3 (fun a => a∈v5::v4::v3::v1::row))
    (omit1 : B3 (fun a => a∈v5::v4::v3::v2::row)) :
    B3 (fun a => a∈v5::v4::v3::v2::v1::row) ↔ ¬FiveSiteObstructions.Obstruction (fun a => a∈row) v1 v2 v3 v4 v5 := by
  constructor
  · intro full ob
    exact FiveSiteObstructions.excludes full (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h))))))
      (fun a ha => Nat.ne_of_gt ((Nat.lt_trans (below a ha) ((Nat.lt_trans ((Nat.lt_trans ((Nat.lt_trans (h12) h23)) h34)) h45)))))
      (Nat.ne_of_gt ((Nat.lt_trans ((Nat.lt_trans ((Nat.lt_trans (h12) h23)) h34)) h45))) (Nat.ne_of_gt ((Nat.lt_trans ((Nat.lt_trans (h23) h34)) h45))) (Nat.ne_of_gt ((Nat.lt_trans (h34) h45))) (Nat.ne_of_gt (h45))
      (by simp) (by simp) (by simp) (by simp) (by simp) ob
  · intro clean
    have older : ∀a∈v1::row,a<v2 := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact h12
      · exact (Nat.lt_trans (below a ha) h12)
    have smaller : ¬FourSiteObstructions.Obstruction (fun a => a∈row) v2 v3 v4 v5 :=
      FourSiteObstructions.excludes omit1 (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h)))))
        (fun a ha => Nat.ne_of_gt ((Nat.lt_trans (below a ha) ((Nat.lt_trans ((Nat.lt_trans ((Nat.lt_trans (h12) h23)) h34)) h45)))))
        (Nat.ne_of_gt ((Nat.lt_trans ((Nat.lt_trans (h23) h34)) h45))) (Nat.ne_of_gt ((Nat.lt_trans (h34) h45))) (Nat.ne_of_gt (h45))
        (by simp) (by simp) (by simp) (by simp)
    apply (FourSiteClassification.iff_no_obstruction (v1::row) v1 v2 v3 v4 v5 (by simp)
      older h23 h34 h45 omit5 omit4 omit3 omit2).mpr
    intro ob
    apply clean
    cases ob with
    | minus2_minus1_plus1_plus1 a ha eq =>
      exact lift_minus2_minus1_plus1_plus1 s v1 v2 v3 v4 v5 a hs h12 h23 h34 h45 below smaller
        (List.mem_cons.mp ha) eq
    | minus2_plus1_minus1_plus1 a ha eq =>
      exact lift_minus2_plus1_minus1_plus1 s v1 v2 v3 v4 v5 a hs h12 h23 h34 h45 below smaller
        (List.mem_cons.mp ha) eq
    | minus1_minus2_plus1_plus1 a ha eq =>
      exact lift_minus1_minus2_plus1_plus1 s v1 v2 v3 v4 v5 a hs h12 h23 h34 h45 below smaller
        (List.mem_cons.mp ha) eq
    | minus1_minus1_minus1_plus1 a b ha hb eq =>
      exact lift_minus1_minus1_minus1_plus1 s v1 v2 v3 v4 v5 a b hs h12 h23 h34 h45 below smaller
        (List.mem_cons.mp ha) (List.mem_cons.mp hb) eq
    | minus1_minus1_minus1_plus2 a ha eq =>
      exact lift_minus1_minus1_minus1_plus2 s v1 v2 v3 v4 v5 a hs h12 h23 h34 h45 below smaller
        (List.mem_cons.mp ha) eq
    | minus1_minus1_plus1_plus1 a b ha hb eq =>
      exact lift_minus1_minus1_plus1_plus1 s v1 v2 v3 v4 v5 a b hs h12 h23 h34 h45 below smaller
        (List.mem_cons.mp ha) (List.mem_cons.mp hb) eq
    | minus1_plus1_minus2_plus1 a ha eq =>
      exact lift_minus1_plus1_minus2_plus1 s v1 v2 v3 v4 v5 a hs h12 h23 h34 h45 below smaller
        (List.mem_cons.mp ha) eq
    | minus1_plus1_minus1_plus1 a b ha hb eq =>
      exact lift_minus1_plus1_minus1_plus1 s v1 v2 v3 v4 v5 a b hs h12 h23 h34 h45 below smaller
        (List.mem_cons.mp ha) (List.mem_cons.mp hb) eq
    | minus1_plus2_minus2_plus1 eq =>
      exact lift_minus1_plus2_minus2_plus1 s v1 v2 v3 v4 v5 hs h12 h23 h34 h45 below smaller
         eq
    | plus1_minus3_plus1_plus1 eq =>
      exact lift_plus1_minus3_plus1_plus1 s v1 v2 v3 v4 v5 hs h12 h23 h34 h45 below smaller
         eq
    | plus1_minus2_minus1_plus1 a ha eq =>
      exact lift_plus1_minus2_minus1_plus1 s v1 v2 v3 v4 v5 a hs h12 h23 h34 h45 below smaller
        (List.mem_cons.mp ha) eq
    | plus1_minus2_minus1_plus2 eq =>
      exact lift_plus1_minus2_minus1_plus2 s v1 v2 v3 v4 v5 hs h12 h23 h34 h45 below smaller
         eq
    | plus1_minus1_minus2_plus1 a ha eq =>
      exact lift_plus1_minus1_minus2_plus1 s v1 v2 v3 v4 v5 a hs h12 h23 h34 h45 below smaller
        (List.mem_cons.mp ha) eq
    | plus1_minus1_minus2_plus2 eq =>
      exact lift_plus1_minus1_minus2_plus2 s v1 v2 v3 v4 v5 hs h12 h23 h34 h45 below smaller
         eq
    | plus1_minus1_minus1_plus1 a b ha hb eq =>
      exact lift_plus1_minus1_minus1_plus1 s v1 v2 v3 v4 v5 a b hs h12 h23 h34 h45 below smaller
        (List.mem_cons.mp ha) (List.mem_cons.mp hb) eq
    | plus1_plus1_minus3_plus1 eq =>
      exact lift_plus1_plus1_minus3_plus1 s v1 v2 v3 v4 v5 hs h12 h23 h34 h45 below smaller
         eq
    | plus1_plus1_minus2_plus1 a ha eq =>
      exact lift_plus1_plus1_minus2_plus1 s v1 v2 v3 v4 v5 a hs h12 h23 h34 h45 below smaller
        (List.mem_cons.mp ha) eq
    | plus2_minus2_minus1_plus1 eq =>
      exact lift_plus2_minus2_minus1_plus1 s v1 v2 v3 v4 v5 hs h12 h23 h34 h45 below smaller
         eq
    | plus2_minus1_minus2_plus1 eq =>
      exact lift_plus2_minus1_minus2_plus1 s v1 v2 v3 v4 v5 hs h12 h23 h34 h45 below smaller
         eq
    | plus2_minus1_minus1_plus1 a ha eq =>
      exact lift_plus2_minus1_minus1_plus1 s v1 v2 v3 v4 v5 a hs h12 h23 h34 h45 below smaller
        (List.mem_cons.mp ha) eq

end Erdos41.FiveSiteClassification
#print axioms Erdos41.FiveSiteObstructions.excludes
#print axioms Erdos41.FiveSiteClassification.iff_no_obstruction
