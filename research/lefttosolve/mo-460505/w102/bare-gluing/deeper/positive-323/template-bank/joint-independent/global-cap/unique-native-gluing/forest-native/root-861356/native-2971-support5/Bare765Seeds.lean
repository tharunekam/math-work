import Bare765Geometry
import SignedJoinTrace

namespace PlaneTranslateCertificate.Bare765Seeds

/-- Original physical signed values used by the three positive plane traces,
with the usual seven-digit ternary displacement encoding. -/
def originalSigns : List (Nat × Nat) :=
  [(1, 0), (4, 734), (5, 32), (27, 32), (29, 392), (33, 393), (34, 32), (35, 112), (47, 765), (88, 327), (101, 453), (121, 1621), (243, 254), (244, 972), (249, 255), (251, 327), (297, 999), (298, 2049), (361, 377), (365, 607), (406, 327), (730, 734), (735, 734), (736, 1095), (931, 2098), (932, 2049), (1131, 650), (1255, 483), (1419, 2098), (1421, 1936), (1427, 1925)]

def Supported {Plane : Type} (I : Incidence (Fin 2187) Plane) : Prop :=
  ∀ x y z : Fin 2187, ∃ P, I.member P x ∧ I.member P y ∧ I.member P z

def Capacity {Plane : Type} (I : Incidence (Fin 2187) Plane) : Prop :=
  ∀ P, ∀ pts : List (Fin 2187), pts.Nodup → (∀ x ∈ pts, I.member P x) → pts.length ≤ 27

/-- Starting with 0, 29, 57, the signed value 29 on axis 247 forces a
28-point plane. No fragment membership or exterior is required as input. -/
theorem seed247_ne29 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (E : SignedEncoding I D) (C : SignedPairCompletion I D)
    (cover : Supported I) (cap : Capacity I)
    (native : ∀ d t : Nat, (d, t) ∈ originalSigns → D d = t) : D 247 ≠ 29 := by
  intro n247_29
  obtain ⟨P, p0, p29, p57⟩ := cover 0 29 57
  obtain ⟨w, hw, encoded⟩ := C.through (0 : Fin 2187) 247 (by decide)
  have ax : pairAxis 0 247 = 247 := by decide
  change w.val = thirdLabel (D (pairAxis 0 247)) 0 247 at encoded
  rw [ax, n247_29] at encoded
  have zw : w = (520 : Fin 2187) := Fin.ext (encoded.trans (by decide))
  have col : I.collinear 0 247 520 := zw ▸ hw
  have values := (E.sums 0 247 520 col).2
  have n273_29 := values.1
  have n302_29 := values.2
  change D (pairAxis 247 520) = tripleSum 0 247 520 at n273_29
  change D (pairAxis 520 0) = tripleSum 0 247 520 at n302_29
  have d273 : pairAxis 247 520 = 273 := by decide
  have d302 : pairAxis 520 0 = 302 := by decide
  have t29 : tripleSum 0 247 520 = 29 := by decide
  rw [d273, t29] at n273_29
  rw [d302, t29] at n302_29
  have n5_32 : D 5 = 32 := native 5 32 (by decide)
  have n27_32 : D 27 = 32 := native 27 32 (by decide)
  have n29_392 : D 29 = 392 := native 29 392 (by decide)
  have n33_393 : D 33 = 393 := native 33 393 (by decide)
  have n243_254 : D 243 = 254 := native 243 254 (by decide)
  have n249_255 : D 249 = 255 := native 249 255 (by decide)
  have n297_999 : D 297 = 999 := native 297 999 (by decide)
  have n298_2049 : D 298 = 2049 := native 298 2049 (by decide)
  have n365_607 : D 365 = 607 := native 365 607 (by decide)
  have p363 := member_of_signed_pair I D C P 29 0 363 29 392 (by decide)
    p29 p0 (by decide) n29_392 (by decide)
  have p336 := member_of_signed_pair I D C P 57 0 336 33 393 (by decide)
    p57 p0 (by decide) n33_393 (by decide)
  have p341 := member_of_signed_pair I D C P 336 363 341 27 32 (by decide)
    p336 p363 (by decide) n27_32 (by decide)
  have p302 := member_of_signed_pair I D C P 341 57 302 365 607 (by decide)
    p341 p57 (by decide) n365_607 (by decide)
  have p546 := member_of_signed_pair I D C P 302 0 546 302 29 (by decide)
    p302 p0 (by decide) n302_29 (by decide)
  have p520 := member_of_signed_pair I D C P 302 29 520 273 29 (by decide)
    p302 p29 (by decide) n273_29 (by decide)
  have p273 := member_of_signed_pair I D C P 546 29 273 302 29 (by decide)
    p546 p29 (by decide) n302_29 (by decide)
  have p552 := member_of_signed_pair I D C P 546 57 552 249 255 (by decide)
    p546 p57 (by decide) n249_255 (by decide)
  have p247 := member_of_signed_pair I D C P 520 0 247 302 29 (by decide)
    p520 p0 (by decide) n302_29 (by decide)
  have p145 := member_of_signed_pair I D C P 520 546 145 29 392 (by decide)
    p520 p546 (by decide) n29_392 (by decide)
  have p494 := member_of_signed_pair I D C P 273 0 494 273 29 (by decide)
    p273 p0 (by decide) n273_29 (by decide)
  have p759 := member_of_signed_pair I D C P 273 57 759 297 999 (by decide)
    p273 p57 (by decide) n297_999 (by decide)
  have p636 := member_of_signed_pair I D C P 273 302 636 29 392 (by decide)
    p273 p302 (by decide) n29_392 (by decide)
  have p55 := member_of_signed_pair I D C P 273 520 55 247 29 (by decide)
    p273 p520 (by decide) n247_29 (by decide)
  have p584 := member_of_signed_pair I D C P 247 302 584 29 392 (by decide)
    p247 p302 (by decide) n29_392 (by decide)
  have p610 := member_of_signed_pair I D C P 247 273 610 29 392 (by decide)
    p247 p273 (by decide) n29_392 (by decide)
  have p90 := member_of_signed_pair I D C P 494 546 90 29 392 (by decide)
    p494 p546 (by decide) n29_392 (by decide)
  have p119 := member_of_signed_pair I D C P 494 520 119 29 392 (by decide)
    p494 p520 (by decide) n29_392 (by decide)
  have p2137 := member_of_signed_pair I D C P 636 341 2137 298 2049 (by decide)
    p636 p341 (by decide) n298_2049 (by decide)
  have p337 := member_of_signed_pair I D C P 636 145 337 247 29 (by decide)
    p636 p145 (by decide) n247_29 (by decide)
  have p392 := member_of_signed_pair I D C P 55 29 392 29 392 (by decide)
    p55 p29 (by decide) n29_392 (by decide)
  have p1 := member_of_signed_pair I D C P 55 57 1 5 32 (by decide)
    p55 p57 (by decide) n5_32 (by decide)
  have p297 := member_of_signed_pair I D C P 55 336 297 365 607 (by decide)
    p55 p336 (by decide) n365_607 (by decide)
  have p349 := member_of_signed_pair I D C P 584 341 349 243 254 (by decide)
    p584 p341 (by decide) n243_254 (by decide)
  have p180 := member_of_signed_pair I D C P 584 636 180 29 392 (by decide)
    p584 p636 (by decide) n29_392 (by decide)
  have members : SignedJoinTrace.Facts (I.member P)
      ([0, 29, 57, 363, 336, 341, 302, 546, 520, 273, 552, 247, 145, 494, 759, 636, 55, 584, 610, 90, 119, 2137, 337, 392, 1, 297, 349, 180] : List (Fin 2187)) := ⟨p0, p29, p57, p363, p336, p341, p302, p546, p520, p273, p552, p247, p145, p494, p759, p636, p55, p584, p610, p90, p119, p2137, p337, p392, p1, p297, p349, p180, True.intro⟩
  have bound := cap P [0, 29, 57, 363, 336, 341, 302, 546, 520, 273, 552, 247, 145, 494, 759, 636, 55, 584, 610, 90, 119, 2137, 337, 392, 1, 297, 349, 180] (by decide) (SignedJoinTrace.facts_mem members)
  exact (by decide : ¬ 28 ≤ 27) bound


/-- Three elementary plane seeds and a finite signed subsystem suffice for
D(765) ≠ 237. Each extra positive membership and each exterior needed in
the translated comparison is derived from the cover and 27-point capacity. -/
theorem threeSeeds765_ne237 {Plane : Type} (I : Incidence (Fin 2187) Plane)
    (D : Nat → Nat) (E : SignedEncoding I D) (C : SignedPairCompletion I D)
    (cover : Supported I) (cap : Capacity I)
    (native : ∀ d t : Nat, (d, t) ∈ originalSigns → D d = t)
    [Decidable (I.collinear 244 491 35)] : D 765 ≠ 237 := by
  intro hypoth
  obtain ⟨A, a0, a4, a88⟩ := cover 0 4 88
  obtain ⟨B, b0, b35, b244⟩ := cover 0 35 244
  have n1_0 : D 1 = 0 := native 1 0 (by decide)
  have n4_734 : D 4 = 734 := native 4 734 (by decide)
  have n34_32 : D 34 = 32 := native 34 32 (by decide)
  have n35_112 : D 35 = 112 := native 35 112 (by decide)
  have n47_765 : D 47 = 765 := native 47 765 (by decide)
  have n88_327 : D 88 = 327 := native 88 327 (by decide)
  have n101_453 : D 101 = 453 := native 101 453 (by decide)
  have n121_1621 : D 121 = 1621 := native 121 1621 (by decide)
  have n243_254 : D 243 = 254 := native 243 254 (by decide)
  have n244_972 : D 244 = 972 := native 244 972 (by decide)
  have n249_255 : D 249 = 255 := native 249 255 (by decide)
  have n251_327 : D 251 = 327 := native 251 327 (by decide)
  have n298_2049 : D 298 = 2049 := native 298 2049 (by decide)
  have n361_377 : D 361 = 377 := native 361 377 (by decide)
  have n406_327 : D 406 = 327 := native 406 327 (by decide)
  have n730_734 : D 730 = 734 := native 730 734 (by decide)
  have n735_734 : D 735 = 734 := native 735 734 (by decide)
  have n736_1095 : D 736 = 1095 := native 736 1095 (by decide)
  have n931_2098 : D 931 = 2098 := native 931 2098 (by decide)
  have n932_2049 : D 932 = 2049 := native 932 2049 (by decide)
  have n1131_650 : D 1131 = 650 := native 1131 650 (by decide)
  have n1255_483 : D 1255 = 483 := native 1255 483 (by decide)
  have n1419_2098 : D 1419 = 2098 := native 1419 2098 (by decide)
  have n1421_1936 : D 1421 = 1936 := native 1421 1936 (by decide)
  have n1427_1925 : D 1427 = 1925 := native 1427 1925 (by decide)
  have a730 := member_of_signed_pair I D C A 4 0 730 4 734 (by decide)
    a4 a0 (by decide) n4_734 (by decide)
  have a251 := member_of_signed_pair I D C A 88 0 251 88 327 (by decide)
    a88 a0 (by decide) n88_327 (by decide)
  have b89 := member_of_signed_pair I D C B 35 0 89 35 112 (by decide)
    b35 b0 (by decide) n35_112 (by decide)
  have b731 := member_of_signed_pair I D C B 244 0 731 244 972 (by decide)
    b244 b0 (by decide) n244_972 (by decide)
  have b249out : ¬ I.member B 249 := by
    intro e249
    have e0 := b0
    have e35 := b35
    have e244 := b244
    have e89 := member_of_signed_pair I D C B 35 0 89 35 112 (by decide)
      e35 e0 (by decide) n35_112 (by decide)
    have e731 := member_of_signed_pair I D C B 244 0 731 244 972 (by decide)
      e244 e0 (by decide) n244_972 (by decide)
    have e15 := member_of_signed_pair I D C B 249 0 15 249 255 (by decide)
      e249 e0 (by decide) n249_255 (by decide)
    have e1858 := member_of_signed_pair I D C B 249 35 1858 298 2049 (by decide)
      e249 e35 (by decide) n298_2049 (by decide)
    have e979 := member_of_signed_pair I D C B 249 244 979 4 734 (by decide)
      e249 e244 (by decide) n4_734 (by decide)
    have e1 := member_of_signed_pair I D C B 89 249 1 406 327 (by decide)
      e89 e249 (by decide) n406_327 (by decide)
    have e736 := member_of_signed_pair I D C B 15 35 736 47 765 (by decide)
      e15 e35 (by decide) n47_765 (by decide)
    have e361 := member_of_signed_pair I D C B 15 89 361 101 453 (by decide)
      e15 e89 (by decide) n101_453 (by decide)
    have e87 := member_of_signed_pair I D C B 1858 0 87 1421 1936 (by decide)
      e1858 e0 (by decide) n1421_1936 (by decide)
    have e735 := member_of_signed_pair I D C B 1858 89 735 1255 483 (by decide)
      e1858 e89 (by decide) n1255_483 (by decide)
    have e88 := member_of_signed_pair I D C B 1858 15 88 1427 1925 (by decide)
      e1858 e15 (by decide) n1427_1925 (by decide)
    have e816 := member_of_signed_pair I D C B 979 731 816 251 327 (by decide)
      e979 e731 (by decide) n251_327 (by decide)
    have e2 := member_of_signed_pair I D C B 1 0 2 1 0 (by decide)
      e1 e0 (by decide) n1_0 (by decide)
    have e8 := member_of_signed_pair I D C B 1 35 8 34 32 (by decide)
      e1 e35 (by decide) n34_32 (by decide)
    have e9 := member_of_signed_pair I D C B 1 244 9 243 254 (by decide)
      e1 e244 (by decide) n243_254 (by decide)
    have e5 := member_of_signed_pair I D C B 1 731 5 730 734 (by decide)
      e1 e731 (by decide) n730_734 (by decide)
    have e251 := member_of_signed_pair I D C B 1 1858 251 1419 2098 (by decide)
      e1 e1858 (by decide) n1419_2098 (by decide)
    have e362 := member_of_signed_pair I D C B 736 0 362 736 1095 (by decide)
      e736 e0 (by decide) n736_1095 (by decide)
    have e1466 := member_of_signed_pair I D C B 736 731 1466 4 734 (by decide)
      e736 e731 (by decide) n4_734 (by decide)
    have e360 := member_of_signed_pair I D C B 736 1858 360 1131 650 (by decide)
      e736 e1858 (by decide) n1131_650 (by decide)
    have e744 := member_of_signed_pair I D C B 736 979 744 243 254 (by decide)
      e736 e979 (by decide) n243_254 (by decide)
    have e6 := member_of_signed_pair I D C B 736 1 6 735 734 (by decide)
      e736 e1 (by decide) n735_734 (by decide)
    have e16 := member_of_signed_pair I D C B 361 0 16 361 377 (by decide)
      e361 e0 (by decide) n361_377 (by decide)
    have e1857 := member_of_signed_pair I D C B 361 249 1857 121 1621 (by decide)
      e361 e249 (by decide) n121_1621 (by decide)
    have members : SignedJoinTrace.Facts (I.member B)
        ([0, 35, 244, 249, 89, 731, 15, 1858, 979, 1, 736, 361, 87, 735, 88, 816, 2, 8, 9, 5, 251, 362, 1466, 360, 744, 6, 16, 1857] : List (Fin 2187)) := ⟨e0, e35, e244, e249, e89, e731, e15, e1858, e979, e1, e736, e361, e87, e735, e88, e816, e2, e8, e9, e5, e251, e362, e1466, e360, e744, e6, e16, e1857, True.intro⟩
    have bound := cap B [0, 35, 244, 249, 89, 731, 15, 1858, 979, 1, 736, 361, 87, 735, 88, 816, 2, 8, 9, 5, 251, 362, 1466, 360, 744, 6, 16, 1857] (by decide) (SignedJoinTrace.facts_mem members)
    exact (by decide : ¬ 28 ≤ 27) bound
  exact seed247_ne29 I D E C cover cap native
    (bare765_forces247 I D E C A B a0 a4 a88 a251 a730 b0 b35 b89 b244 b731
      b249out n932_2049 n931_2098 hypoth)

end PlaneTranslateCertificate.Bare765Seeds

#print axioms PlaneTranslateCertificate.Bare765Seeds.seed247_ne29
#print axioms PlaneTranslateCertificate.Bare765Seeds.threeSeeds765_ne237
