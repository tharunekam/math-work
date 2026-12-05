import SignedThirdExclusion

namespace PlaneTranslateCertificate

/-- Membership propagates through the physically encoded third point of a known signed pair. -/
theorem member_of_signed_pair {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (C : SignedPairCompletion I D) (P : Plane)
    (x y z : Fin 2187) (d t : Nat) (hne : x ≠ y)
    (hx : I.member P x) (hy : I.member P y)
    (axis : pairAxis x.val y.val = d) (value : D d = t)
    (third : thirdLabel t x.val y.val = z.val) : I.member P z := by
  obtain ⟨v, col, hv⟩ := C.through x y hne
  rw [axis, value] at hv
  have same : v = z := Fin.ext (hv.trans third)
  exact same ▸ I.lineClosed P x y v hne hx hy col

private def memberChain {α : Type} (p : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => p x ∧ memberChain p xs

private theorem chainMembers {α : Type} {p : α → Prop} {xs : List α} :
    memberChain p xs → ∀ x ∈ xs, p x := by
  induction xs with
  | nil =>
    intro h x hx
    cases hx
  | cons a as ih =>
    intro h x hx
    rcases List.mem_cons.mp hx with e | e
    · cases e
      exact h.1
    · exact ih h.2 x e

private def points142 : List (Fin 2187) :=
  [0, 324, 795, 1330, 1456, 1498, 1865, 754, 959, 966, 1281, 1292, 1972, 2042, 2112, 2130, 416, 2092, 2142, 71, 349, 592, 1730, 1931, 15, 249, 220, 8]

/-- Under specimen 323's primary 1660's certified signed and physical facts,
the single additional orbit D(112)=1265 forces 28 distinct points in fragment 667.
P is fragment 659 and Q is fragment 667. The thirteen implications below are
the required directions of independently checked primary incidence equalities. -/
theorem specimen323_primary1660_excludes_sum112_1265 {Plane : Type}
    (I : Incidence (Fin 2187) Plane) (D : Nat → Nat)
    (C : SignedPairCompletion I D) (E : SignedEncoding I D) (P Q : Plane)
    (cap : ∀ ls : List (Fin 2187), ls.Nodup → (∀ x ∈ ls, I.member Q x) → ls.length ≤ 27)
    (h1254 : D 1254 = 1925)
    (h1255 : D 1255 = 483)
    (h120 : D 120 = 607)
    (h122 : D 122 = 687)
    (h961 : D 961 = 1865)
    (h243 : D 243 = 254)
    (m659_0 : I.member P 0)
    (m659_1396 : I.member P 1396)
    (m667_0 : I.member Q 0)
    (m667_324 : I.member Q 324)
    (m667_795 : I.member Q 795)
    (m667_1330 : I.member Q 1330)
    (m667_1456 : I.member Q 1456)
    (m667_1498 : I.member Q 1498)
    (m667_1865 : I.member Q 1865)
    (link667_754 : I.member P 112 → I.member Q 754)
    (link667_959 : I.member P 112 → I.member Q 959)
    (link667_966 : I.member P 112 → I.member Q 966)
    (link667_1281 : I.member P 112 → I.member Q 1281)
    (link667_1292 : I.member P 112 → I.member Q 1292)
    (link667_1972 : I.member P 112 → I.member Q 1972)
    (link667_2042 : I.member P 112 → I.member Q 2042)
    (link667_2112 : I.member P 112 → I.member Q 2112)
    (link667_2130 : I.member P 112 → I.member Q 2130)
    (link667_416 : I.member Q 2092 → I.member Q 416)
    (link667_71 : I.member Q 349 → I.member Q 71)
    (link667_15 : I.member Q 249 → I.member Q 15)
    (link667_8 : I.member Q 330 → I.member Q 8) : D 112 ≠ 1265 := by
  intro h112
  have h1396 : D 1396 = 1265 := by
    obtain ⟨z, col, hz⟩ := C.through (0 : Fin 2187) 112 (by decide)
    have ax : pairAxis 0 112 = 112 := by decide
    change z.val = thirdLabel (D (pairAxis 0 112)) 0 112 at hz
    rw [ax, h112] at hz
    have dest : thirdLabel 1265 0 112 = (1396 : Fin 2187).val := by decide
    have zeq : z = (1396 : Fin 2187) := Fin.ext (hz.trans dest)
    subst z
    have cs := (E.sums 0 112 1396 col).2.2
    change D (pairAxis 1396 0) = tripleSum 0 112 1396 at cs
    have af : pairAxis 1396 0 = 1396 := by decide
    have sf : tripleSum 0 112 1396 = 1265 := by decide
    simpa only [af, sf] using cs
  have m659_112 : I.member P 112 :=
    member_of_signed_pair I D C P 0 1396 112 1396 1265
      (by decide) m659_0 m659_1396 (by decide) h1396 (by decide)
  have m667_754 : I.member Q 754 := link667_754 m659_112
  have m667_959 : I.member Q 959 := link667_959 m659_112
  have m667_966 : I.member Q 966 := link667_966 m659_112
  have m667_1281 : I.member Q 1281 := link667_1281 m659_112
  have m667_1292 : I.member Q 1292 := link667_1292 m659_112
  have m667_1972 : I.member Q 1972 := link667_1972 m659_112
  have m667_2042 : I.member Q 2042 := link667_2042 m659_112
  have m667_2112 : I.member Q 2112 := link667_2112 m659_112
  have m667_2130 : I.member Q 2130 := link667_2130 m659_112
  have m667_2092 : I.member Q 2092 :=
    member_of_signed_pair I D C Q 754 966 2092 112 1265
      (by decide) m667_754 m667_966 (by decide) h112 (by decide)
  have m667_416 : I.member Q 416 := link667_416 m667_2092
  have m667_2142 : I.member Q 2142 :=
    member_of_signed_pair I D C Q 754 1972 2142 1254 1925
      (by decide) m667_754 m667_1972 (by decide) h1254 (by decide)
  have m667_349 : I.member Q 349 :=
    member_of_signed_pair I D C Q 1972 2112 349 112 1265
      (by decide) m667_1972 m667_2112 (by decide) h112 (by decide)
  have m667_71 : I.member Q 71 := link667_71 m667_349
  have m667_592 : I.member Q 592 :=
    member_of_signed_pair I D C Q 959 2130 592 1255 483
      (by decide) m667_959 m667_2130 (by decide) h1255 (by decide)
  have m667_1730 : I.member Q 1730 :=
    member_of_signed_pair I D C Q 1972 2092 1730 120 607
      (by decide) m667_1972 m667_2092 (by decide) h120 (by decide)
  have m667_1931 : I.member Q 1931 :=
    member_of_signed_pair I D C Q 2130 2092 1931 122 687
      (by decide) m667_2130 m667_2092 (by decide) h122 (by decide)
  have m667_249 : I.member Q 249 :=
    member_of_signed_pair I D C Q 2042 2142 249 112 1265
      (by decide) m667_2042 m667_2142 (by decide) h112 (by decide)
  have m667_15 : I.member Q 15 := link667_15 m667_249
  have m667_220 : I.member Q 220 :=
    member_of_signed_pair I D C Q 2142 592 220 961 1865
      (by decide) m667_2142 m667_592 (by decide) h961 (by decide)
  have m667_330 : I.member Q 330 :=
    member_of_signed_pair I D C Q 349 592 330 243 254
      (by decide) m667_349 m667_592 (by decide) h243 (by decide)
  have m667_8 : I.member Q 8 := link667_8 m667_330
  have inside : memberChain (I.member Q) points142 :=
    ⟨m667_0, m667_324, m667_795, m667_1330, m667_1456, m667_1498, m667_1865, m667_754, m667_959, m667_966, m667_1281, m667_1292, m667_1972, m667_2042, m667_2112, m667_2130, m667_416, m667_2092, m667_2142, m667_71, m667_349, m667_592, m667_1730, m667_1931, m667_15, m667_249, m667_220, m667_8, True.intro⟩
  have bound := cap points142 (by decide) (chainMembers inside)
  exact (by decide : ¬ (28 ≤ 27)) bound

end PlaneTranslateCertificate

#print axioms PlaneTranslateCertificate.member_of_signed_pair
#print axioms PlaneTranslateCertificate.specimen323_primary1660_excludes_sum112_1265
