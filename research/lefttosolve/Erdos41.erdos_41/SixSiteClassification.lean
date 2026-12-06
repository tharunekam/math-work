module
prelude
public import FiveSiteClassification

@[expose] public section
namespace Erdos41.SixSiteObstructions
open PrefixTransplant

inductive Obstruction (A : Nat → Prop) (v1 v2 v3 v4 v5 v6 : Nat) : Prop where
  | minus1_plus1_plus1_minus1_minus1_plus1 : v6+v3+v2=v1+v4+v5 → Obstruction A v1 v2 v3 v4 v5 v6
  | plus1_minus1_minus1_minus1_plus1_plus1 : v6+v5+v1=v2+v3+v4 → Obstruction A v1 v2 v3 v4 v5 v6
  | plus1_minus1_minus1_plus1_minus1_plus1 : v6+v4+v1=v2+v3+v5 → Obstruction A v1 v2 v3 v4 v5 v6
  | plus1_minus1_plus1_minus1_minus1_plus1 : v6+v3+v1=v2+v4+v5 → Obstruction A v1 v2 v3 v4 v5 v6
  | plus1_plus1_minus1_minus1_minus1_plus1 : v6+v2+v1=v3+v4+v5 → Obstruction A v1 v2 v3 v4 v5 v6

theorem excludes {A Q : Nat → Prop} {v1 v2 v3 v4 v5 v6 : Nat} (B : B3 Q) (_old : ∀a,A a → Q a)
    (_fresh : ∀a,A a → v6≠a) (dv1 : v6≠v1) (dv2 : v6≠v2) (dv3 : v6≠v3) (dv4 : v6≠v4) (dv5 : v6≠v5)
    (qv1 : Q v1) (qv2 : Q v2) (qv3 : Q v3) (qv4 : Q v4) (qv5 : Q v5) (qv6 : Q v6) : Obstruction A v1 v2 v3 v4 v5 v6 → False := by
  intro ob
  cases ob with
  | minus1_plus1_plus1_minus1_minus1_plus1 eq =>
    exact SevenPairObstructions.collide B v6 v3 v2 v1 v4 v5
      qv6 qv3 qv2 qv1 qv4 qv5 dv1 dv4 dv5 eq
  | plus1_minus1_minus1_minus1_plus1_plus1 eq =>
    exact SevenPairObstructions.collide B v6 v5 v1 v2 v3 v4
      qv6 qv5 qv1 qv2 qv3 qv4 dv2 dv3 dv4 eq
  | plus1_minus1_minus1_plus1_minus1_plus1 eq =>
    exact SevenPairObstructions.collide B v6 v4 v1 v2 v3 v5
      qv6 qv4 qv1 qv2 qv3 qv5 dv2 dv3 dv5 eq
  | plus1_minus1_plus1_minus1_minus1_plus1 eq =>
    exact SevenPairObstructions.collide B v6 v3 v1 v2 v4 v5
      qv6 qv3 qv1 qv2 qv4 qv5 dv2 dv4 dv5 eq
  | plus1_plus1_minus1_minus1_minus1_plus1 eq =>
    exact SevenPairObstructions.collide B v6 v2 v1 v3 v4 v5
      qv6 qv2 qv1 qv3 qv4 qv5 dv3 dv4 dv5 eq

end Erdos41.SixSiteObstructions

namespace Erdos41.SixSiteClassification
open PrefixTransplant
open SevenPairClassification (choose encode)

private theorem lift_minus1_minus1_minus1_plus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 v6 a : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_h56 : v5<v6) (below : ∀a,A a → a<v1)
    (smaller : ¬FiveSiteObstructions.Obstruction A v2 v3 v4 v5 v6)
    (ha : a=v1 ∨ A a)
    (eq : v6+v5+a=v2+v3+v4) : SixSiteObstructions.Obstruction A v1 v2 v3 v4 v5 v6 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  have la := below a₀ ha₀
  cases ia <;> simp only [choose] at eq
  · exact False.elim (smaller (.minus1_minus1_minus1_plus1_plus1 a₀ ha₀ (by omega)))
  · exact .plus1_minus1_minus1_minus1_plus1_plus1 (by omega)

private theorem lift_minus1_minus1_plus1_minus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 v6 a : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_h56 : v5<v6) (below : ∀a,A a → a<v1)
    (smaller : ¬FiveSiteObstructions.Obstruction A v2 v3 v4 v5 v6)
    (ha : a=v1 ∨ A a)
    (eq : v6+v4+a=v2+v3+v5) : SixSiteObstructions.Obstruction A v1 v2 v3 v4 v5 v6 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  have la := below a₀ ha₀
  cases ia <;> simp only [choose] at eq
  · exact False.elim (smaller (.minus1_minus1_plus1_minus1_plus1 a₀ ha₀ (by omega)))
  · exact .plus1_minus1_minus1_plus1_minus1_plus1 (by omega)

private theorem lift_minus1_plus1_minus1_minus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 v6 a : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_h56 : v5<v6) (below : ∀a,A a → a<v1)
    (smaller : ¬FiveSiteObstructions.Obstruction A v2 v3 v4 v5 v6)
    (ha : a=v1 ∨ A a)
    (eq : v6+v3+a=v2+v4+v5) : SixSiteObstructions.Obstruction A v1 v2 v3 v4 v5 v6 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  have la := below a₀ ha₀
  cases ia <;> simp only [choose] at eq
  · exact False.elim (smaller (.minus1_plus1_minus1_minus1_plus1 a₀ ha₀ (by omega)))
  · exact .plus1_minus1_plus1_minus1_minus1_plus1 (by omega)

private theorem lift_minus1_plus1_plus1_minus2_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 v6 : Nat) (_hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_h56 : v5<v6) (_below : ∀a,A a → a<v1)
    (smaller : ¬FiveSiteObstructions.Obstruction A v2 v3 v4 v5 v6)

    (eq : v6+v4+v3=v2+v5+v5) : SixSiteObstructions.Obstruction A v1 v2 v3 v4 v5 v6 := by
  exact False.elim (smaller (.minus1_plus1_plus1_minus2_plus1 (by omega)))

private theorem lift_minus1_plus2_minus1_minus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 v6 : Nat) (_hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_h56 : v5<v6) (_below : ∀a,A a → a<v1)
    (smaller : ¬FiveSiteObstructions.Obstruction A v2 v3 v4 v5 v6)

    (eq : v6+v3+v3=v2+v4+v5) : SixSiteObstructions.Obstruction A v1 v2 v3 v4 v5 v6 := by
  exact False.elim (smaller (.minus1_plus2_minus1_minus1_plus1 (by omega)))

private theorem lift_plus1_minus2_minus1_plus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 v6 : Nat) (_hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_h56 : v5<v6) (_below : ∀a,A a → a<v1)
    (smaller : ¬FiveSiteObstructions.Obstruction A v2 v3 v4 v5 v6)

    (eq : v6+v5+v2=v3+v3+v4) : SixSiteObstructions.Obstruction A v1 v2 v3 v4 v5 v6 := by
  exact False.elim (smaller (.plus1_minus2_minus1_plus1_plus1 (by omega)))

private theorem lift_plus1_minus2_plus1_minus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 v6 : Nat) (_hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_h56 : v5<v6) (_below : ∀a,A a → a<v1)
    (smaller : ¬FiveSiteObstructions.Obstruction A v2 v3 v4 v5 v6)

    (eq : v6+v4+v2=v3+v3+v5) : SixSiteObstructions.Obstruction A v1 v2 v3 v4 v5 v6 := by
  exact False.elim (smaller (.plus1_minus2_plus1_minus1_plus1 (by omega)))

private theorem lift_plus1_minus1_minus2_plus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 v6 : Nat) (_hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_h56 : v5<v6) (_below : ∀a,A a → a<v1)
    (smaller : ¬FiveSiteObstructions.Obstruction A v2 v3 v4 v5 v6)

    (eq : v6+v5+v2=v3+v4+v4) : SixSiteObstructions.Obstruction A v1 v2 v3 v4 v5 v6 := by
  exact False.elim (smaller (.plus1_minus1_minus2_plus1_plus1 (by omega)))

private theorem lift_plus1_minus1_minus1_minus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 v6 a : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_h56 : v5<v6) (below : ∀a,A a → a<v1)
    (smaller : ¬FiveSiteObstructions.Obstruction A v2 v3 v4 v5 v6)
    (ha : a=v1 ∨ A a)
    (eq : v6+v2+a=v3+v4+v5) : SixSiteObstructions.Obstruction A v1 v2 v3 v4 v5 v6 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  have la := below a₀ ha₀
  cases ia <;> simp only [choose] at eq
  · exact False.elim (smaller (.plus1_minus1_minus1_minus1_plus1 a₀ ha₀ (by omega)))
  · exact .plus1_plus1_minus1_minus1_minus1_plus1 (by omega)

private theorem lift_plus1_minus1_minus1_minus1_plus2 {A : Nat → Prop} (s v1 v2 v3 v4 v5 v6 : Nat) (_hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_h56 : v5<v6) (_below : ∀a,A a → a<v1)
    (smaller : ¬FiveSiteObstructions.Obstruction A v2 v3 v4 v5 v6)

    (eq : v6+v6+v2=v3+v4+v5) : SixSiteObstructions.Obstruction A v1 v2 v3 v4 v5 v6 := by
  exact False.elim (smaller (.plus1_minus1_minus1_minus1_plus2 (by omega)))

private theorem lift_plus1_minus1_plus1_minus2_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 v6 : Nat) (_hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_h56 : v5<v6) (_below : ∀a,A a → a<v1)
    (smaller : ¬FiveSiteObstructions.Obstruction A v2 v3 v4 v5 v6)

    (eq : v6+v4+v2=v3+v5+v5) : SixSiteObstructions.Obstruction A v1 v2 v3 v4 v5 v6 := by
  exact False.elim (smaller (.plus1_minus1_plus1_minus2_plus1 (by omega)))

private theorem lift_plus1_plus1_minus2_minus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 v6 : Nat) (_hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_h56 : v5<v6) (_below : ∀a,A a → a<v1)
    (smaller : ¬FiveSiteObstructions.Obstruction A v2 v3 v4 v5 v6)

    (eq : v6+v3+v2=v4+v4+v5) : SixSiteObstructions.Obstruction A v1 v2 v3 v4 v5 v6 := by
  exact False.elim (smaller (.plus1_plus1_minus2_minus1_plus1 (by omega)))

private theorem lift_plus1_plus1_minus1_minus2_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 v6 : Nat) (_hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_h56 : v5<v6) (_below : ∀a,A a → a<v1)
    (smaller : ¬FiveSiteObstructions.Obstruction A v2 v3 v4 v5 v6)

    (eq : v6+v3+v2=v4+v5+v5) : SixSiteObstructions.Obstruction A v1 v2 v3 v4 v5 v6 := by
  exact False.elim (smaller (.plus1_plus1_minus1_minus2_plus1 (by omega)))

private theorem lift_plus1_plus1_minus1_minus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 v6 a : Nat) (hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_h56 : v5<v6) (below : ∀a,A a → a<v1)
    (smaller : ¬FiveSiteObstructions.Obstruction A v2 v3 v4 v5 v6)
    (ha : a=v1 ∨ A a)
    (eq : v6+v3+v2=v4+v5+a) : SixSiteObstructions.Obstruction A v1 v2 v3 v4 v5 v6 := by
  obtain ⟨ia,a₀,ha₀,rfl⟩ := encode s v1 a hs ha
  have la := below a₀ ha₀
  cases ia <;> simp only [choose] at eq
  · exact False.elim (smaller (.plus1_plus1_minus1_minus1_plus1 a₀ ha₀ (by omega)))
  · exact .minus1_plus1_plus1_minus1_minus1_plus1 (by omega)

private theorem lift_plus2_minus1_minus1_minus1_plus1 {A : Nat → Prop} (s v1 v2 v3 v4 v5 v6 : Nat) (_hs : A s)
    (_h12 : v1<v2) (_h23 : v2<v3) (_h34 : v3<v4) (_h45 : v4<v5) (_h56 : v5<v6) (_below : ∀a,A a → a<v1)
    (smaller : ¬FiveSiteObstructions.Obstruction A v2 v3 v4 v5 v6)

    (eq : v6+v2+v2=v3+v4+v5) : SixSiteObstructions.Obstruction A v1 v2 v3 v4 v5 v6 := by
  exact False.elim (smaller (.plus2_minus1_minus1_minus1_plus1 (by omega)))

/-- Each maximal proper subextension is B3. Under these hypotheses, the
explicit signed profiles are necessary and sufficient for joint failure. -/
theorem iff_no_obstruction (row : List Nat) (s v1 v2 v3 v4 v5 v6 : Nat) (hs : s∈row)
    (below : ∀a∈row,a<v1) (h12 : v1<v2) (h23 : v2<v3) (h34 : v3<v4) (h45 : v4<v5) (h56 : v5<v6)
    (omit6 : B3 (fun a => a∈v5::v4::v3::v2::v1::row))
    (omit5 : B3 (fun a => a∈v6::v4::v3::v2::v1::row))
    (omit4 : B3 (fun a => a∈v6::v5::v3::v2::v1::row))
    (omit3 : B3 (fun a => a∈v6::v5::v4::v2::v1::row))
    (omit2 : B3 (fun a => a∈v6::v5::v4::v3::v1::row))
    (omit1 : B3 (fun a => a∈v6::v5::v4::v3::v2::row)) :
    B3 (fun a => a∈v6::v5::v4::v3::v2::v1::row) ↔ ¬SixSiteObstructions.Obstruction (fun a => a∈row) v1 v2 v3 v4 v5 v6 := by
  constructor
  · intro full ob
    exact SixSiteObstructions.excludes full (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h)))))))
      (fun a ha => Nat.ne_of_gt ((Nat.lt_trans (below a ha) ((Nat.lt_trans ((Nat.lt_trans ((Nat.lt_trans ((Nat.lt_trans (h12) h23)) h34)) h45)) h56)))))
      (Nat.ne_of_gt ((Nat.lt_trans ((Nat.lt_trans ((Nat.lt_trans ((Nat.lt_trans (h12) h23)) h34)) h45)) h56))) (Nat.ne_of_gt ((Nat.lt_trans ((Nat.lt_trans ((Nat.lt_trans (h23) h34)) h45)) h56))) (Nat.ne_of_gt ((Nat.lt_trans ((Nat.lt_trans (h34) h45)) h56))) (Nat.ne_of_gt ((Nat.lt_trans (h45) h56))) (Nat.ne_of_gt (h56))
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) ob
  · intro clean
    have older : ∀a∈v1::row,a<v2 := by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact h12
      · exact (Nat.lt_trans (below a ha) h12)
    have smaller : ¬FiveSiteObstructions.Obstruction (fun a => a∈row) v2 v3 v4 v5 v6 :=
      FiveSiteObstructions.excludes omit1 (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h))))))
        (fun a ha => Nat.ne_of_gt ((Nat.lt_trans (below a ha) ((Nat.lt_trans ((Nat.lt_trans ((Nat.lt_trans ((Nat.lt_trans (h12) h23)) h34)) h45)) h56)))))
        (Nat.ne_of_gt ((Nat.lt_trans ((Nat.lt_trans ((Nat.lt_trans (h23) h34)) h45)) h56))) (Nat.ne_of_gt ((Nat.lt_trans ((Nat.lt_trans (h34) h45)) h56))) (Nat.ne_of_gt ((Nat.lt_trans (h45) h56))) (Nat.ne_of_gt (h56))
        (by simp) (by simp) (by simp) (by simp) (by simp)
    apply (FiveSiteClassification.iff_no_obstruction (v1::row) v1 v2 v3 v4 v5 v6 (by simp)
      older h23 h34 h45 h56 omit6 omit5 omit4 omit3 omit2).mpr
    intro ob
    apply clean
    cases ob with
    | minus1_minus1_minus1_plus1_plus1 a ha eq =>
      exact lift_minus1_minus1_minus1_plus1_plus1 s v1 v2 v3 v4 v5 v6 a hs h12 h23 h34 h45 h56 below smaller
        (List.mem_cons.mp ha) eq
    | minus1_minus1_plus1_minus1_plus1 a ha eq =>
      exact lift_minus1_minus1_plus1_minus1_plus1 s v1 v2 v3 v4 v5 v6 a hs h12 h23 h34 h45 h56 below smaller
        (List.mem_cons.mp ha) eq
    | minus1_plus1_minus1_minus1_plus1 a ha eq =>
      exact lift_minus1_plus1_minus1_minus1_plus1 s v1 v2 v3 v4 v5 v6 a hs h12 h23 h34 h45 h56 below smaller
        (List.mem_cons.mp ha) eq
    | minus1_plus1_plus1_minus2_plus1 eq =>
      exact lift_minus1_plus1_plus1_minus2_plus1 s v1 v2 v3 v4 v5 v6 hs h12 h23 h34 h45 h56 below smaller
         eq
    | minus1_plus2_minus1_minus1_plus1 eq =>
      exact lift_minus1_plus2_minus1_minus1_plus1 s v1 v2 v3 v4 v5 v6 hs h12 h23 h34 h45 h56 below smaller
         eq
    | plus1_minus2_minus1_plus1_plus1 eq =>
      exact lift_plus1_minus2_minus1_plus1_plus1 s v1 v2 v3 v4 v5 v6 hs h12 h23 h34 h45 h56 below smaller
         eq
    | plus1_minus2_plus1_minus1_plus1 eq =>
      exact lift_plus1_minus2_plus1_minus1_plus1 s v1 v2 v3 v4 v5 v6 hs h12 h23 h34 h45 h56 below smaller
         eq
    | plus1_minus1_minus2_plus1_plus1 eq =>
      exact lift_plus1_minus1_minus2_plus1_plus1 s v1 v2 v3 v4 v5 v6 hs h12 h23 h34 h45 h56 below smaller
         eq
    | plus1_minus1_minus1_minus1_plus1 a ha eq =>
      exact lift_plus1_minus1_minus1_minus1_plus1 s v1 v2 v3 v4 v5 v6 a hs h12 h23 h34 h45 h56 below smaller
        (List.mem_cons.mp ha) eq
    | plus1_minus1_minus1_minus1_plus2 eq =>
      exact lift_plus1_minus1_minus1_minus1_plus2 s v1 v2 v3 v4 v5 v6 hs h12 h23 h34 h45 h56 below smaller
         eq
    | plus1_minus1_plus1_minus2_plus1 eq =>
      exact lift_plus1_minus1_plus1_minus2_plus1 s v1 v2 v3 v4 v5 v6 hs h12 h23 h34 h45 h56 below smaller
         eq
    | plus1_plus1_minus2_minus1_plus1 eq =>
      exact lift_plus1_plus1_minus2_minus1_plus1 s v1 v2 v3 v4 v5 v6 hs h12 h23 h34 h45 h56 below smaller
         eq
    | plus1_plus1_minus1_minus2_plus1 eq =>
      exact lift_plus1_plus1_minus1_minus2_plus1 s v1 v2 v3 v4 v5 v6 hs h12 h23 h34 h45 h56 below smaller
         eq
    | plus1_plus1_minus1_minus1_plus1 a ha eq =>
      exact lift_plus1_plus1_minus1_minus1_plus1 s v1 v2 v3 v4 v5 v6 a hs h12 h23 h34 h45 h56 below smaller
        (List.mem_cons.mp ha) eq
    | plus2_minus1_minus1_minus1_plus1 eq =>
      exact lift_plus2_minus1_minus1_minus1_plus1 s v1 v2 v3 v4 v5 v6 hs h12 h23 h34 h45 h56 below smaller
         eq

end Erdos41.SixSiteClassification
#print axioms Erdos41.SixSiteObstructions.excludes
#print axioms Erdos41.SixSiteClassification.iff_no_obstruction
