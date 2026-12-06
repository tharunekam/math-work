import ConditionalIntersectionLines

namespace W102.NativeForest733
open PlaneTranslateCertificate

def row19_2597 : List (Nat × Nat) :=
  [(35, 112), (89, 112), (112, 1129), (135, 112), (994, 0), (1017, 1129), (1052, 89), (1071, 0), (1106, 0), (1129, 89), (1160, 1129), (1183, 0), (1206, 89)]

def carriers112 : List (List (Nat × Nat)) :=
  [row19_2597]

def row0_1159 : List (Nat × Nat) :=
  [(15, 255), (249, 255), (255, 1727), (261, 255), (733, 0), (739, 0), (754, 1727), (973, 1727), (988, 0), (994, 0), (1222, 15), (1228, 15), (1234, 15)]

def row0_1160 : List (Nat × Nat) :=
  [(15, 255), (249, 255), (255, 1727), (261, 255), (733, 0), (739, 0), (754, 1727), (973, 1727), (988, 0), (994, 0), (1222, 21), (1228, 21), (1234, 21)]

def row0_2743 : List (Nat × Nat) :=
  [(15, 255), (249, 255), (255, 1727), (261, 255), (733, 0), (739, 249), (754, 1727), (973, 1727), (988, 249), (994, 0), (1222, 0), (1228, 249), (1234, 0)]

def row0_2744 : List (Nat × Nat) :=
  [(15, 255), (249, 255), (255, 1727), (261, 255), (733, 0), (739, 489), (754, 1727), (973, 1727), (988, 489), (994, 0), (1222, 0), (1228, 489), (1234, 0)]

def row0_4327 : List (Nat × Nat) :=
  [(15, 255), (249, 255), (255, 1727), (261, 255), (733, 261), (739, 0), (754, 1727), (973, 1727), (988, 0), (994, 261), (1222, 0), (1228, 261), (1234, 0)]

def row0_4328 : List (Nat × Nat) :=
  [(15, 255), (249, 255), (255, 1727), (261, 255), (733, 495), (739, 0), (754, 1727), (973, 1727), (988, 0), (994, 495), (1222, 0), (1228, 495), (1234, 0)]

def carriers255 : List (List (Nat × Nat)) :=
  [row0_1159, row0_1160, row0_2743, row0_2744, row0_4327, row0_4328]

def row10_1584 : List (Nat × Nat) :=
  [(30, 0), (349, 1854), (370, 1487), (400, 0), (733, 0), (763, 1854), (784, 349), (1073, 1487), (1103, 1854), (1133, 349), (1392, 0), (1413, 1487), (1443, 349)]

def row10_3168 : List (Nat × Nat) :=
  [(30, 0), (349, 1854), (370, 0), (400, 2146), (733, 2146), (763, 1854), (784, 349), (1073, 0), (1103, 1854), (1133, 349), (1392, 0), (1413, 2146), (1443, 349)]

def carriers349 : List (List (Nat × Nat)) :=
  [row10_1584, row10_3168]

def row24_1733 : List (Nat × Nat) :=
  [(45, 281), (263, 281), (281, 778), (299, 281), (733, 0), (778, 263), (796, 0), (993, 0), (1011, 263), (1029, 778), (1229, 778), (1247, 263), (1292, 0)]

def row24_1735 : List (Nat × Nat) :=
  [(45, 281), (263, 281), (281, 1529), (299, 281), (733, 0), (778, 263), (796, 0), (993, 0), (1011, 263), (1029, 1529), (1229, 1529), (1247, 263), (1292, 0)]

def row24_2153 : List (Nat × Nat) :=
  [(45, 281), (263, 281), (281, 1011), (299, 281), (733, 1011), (778, 263), (796, 0), (993, 0), (1011, 263), (1029, 0), (1229, 0), (1247, 263), (1292, 1011)]

def row24_2565 : List (Nat × Nat) :=
  [(45, 281), (263, 281), (281, 1247), (299, 281), (733, 0), (778, 263), (796, 1247), (993, 1247), (1011, 263), (1029, 0), (1229, 0), (1247, 263), (1292, 0)]

def row24_2567 : List (Nat × Nat) :=
  [(45, 281), (263, 281), (281, 1762), (299, 281), (733, 0), (778, 263), (796, 1762), (993, 1762), (1011, 263), (1029, 0), (1229, 0), (1247, 263), (1292, 0)]

def carriers778 : List (List (Nat × Nat)) :=
  [row24_1733, row24_1735, row24_2153, row24_2565, row24_2567]

/-- A retained signed table agrees at all of its recorded physical projective axes. -/
def HasCarrier (D : Nat → Nat) (roster : List (List (Nat × Nat))) : Prop :=
  ∃ row ∈ roster, ∀ p ∈ row, D p.1 = p.2

/-- These four finite completeness premises identify the precise boundary between the
kernel argument and the independently replayed 59,985-row native-host enumeration. -/
structure CarrierCompleteness (D : Nat → Nat) : Prop where
  support112 : D 112 = 1129 → HasCarrier D carriers112
  support255 : D 255 = 1727 → HasCarrier D carriers255
  support349 : D 349 = 1854 → HasCarrier D carriers349
  support778 : D 778 = 263 → HasCarrier D carriers778

/-- The unsigned zero-sum directions form a projective cap. -/
def ShortCap (D : Nat → Nat) : Prop :=
  ∀ a b : Fin 2187, a ≠ 0 → b ≠ 0 → a ≠ b →
    pairAxis 0 a.val = a.val → pairAxis 0 b.val = b.val →
    D a.val = 0 → D b.val = 0 → D (pairAxis a.val b.val) ≠ 0

/-- The original native facts needed by the 25 checked joins. -/
structure OriginalLabels (D : Nat → Nat) : Prop where
  at3 : D 3 = 1856
  at5 : D 5 = 32
  at11 : D 11 = 254
  at15 : D 15 = 255
  at27 : D 27 = 32
  at83 : D 83 = 108
  at120 : D 120 = 607
  at244 : D 244 = 972
  at245 : D 245 = 607
  at251 : D 251 = 327
  at263 : D 263 = 281
  at360 : D 360 = 393
  at361 : D 361 = 377
  at362 : D 362 = 1095
  at735 : D 735 = 734
  at736 : D 736 = 1095
  at783 : D 783 = 999
  at785 : D 785 = 765
  at807 : D 807 = 2108
  at1217 : D 1217 = 1055

/-- The finite signed catalogs and the indicated triangle obstruction exclude every
paired choice for each of the three secondary signed values. -/
theorem carrier_disjunction_exclusions (D : Nat → Nat)
    (short1 : D 1 = 0) (capShort : ShortCap D) (B : CarrierCompleteness D)
    (h112 : D 112 = 1129) (exclude733 : D 1052 = 89 → D 733 ≠ 0) :
    D 255 ≠ 1727 ∧ D 349 ≠ 1854 ∧ D 778 ≠ 263 := by
  obtain ⟨row, chosen, ok⟩ := B.support112 h112
  have eqrw : row = row19_2597 := List.mem_singleton.mp chosen
  subst row
  have h1052 : D 1052 = 89 := ok (1052, 89) (by decide)
  have h994 : D 994 = 0 := ok (994, 0) (by decide)
  have h1071 : D 1071 = 0 := ok (1071, 0) (by decide)
  have no733 := exclude733 h1052
  have no255 : D 255 ≠ 1727 := by
    intro h
    obtain ⟨row, chosen, ok⟩ := B.support255 h
    simp only [carriers255, List.mem_cons, List.not_mem_nil, or_false] at chosen
    rcases chosen with choice | choice | choice | choice | choice | choice
    · subst row
      exact no733 (ok (733, 0) (by decide))
    · subst row
      exact no733 (ok (733, 0) (by decide))
    · subst row
      exact no733 (ok (733, 0) (by decide))
    · subst row
      exact no733 (ok (733, 0) (by decide))
    · subst row
      have wrong : D 994 = 261 := ok (994, 261) (by decide)
      exact (by decide : (0 : Nat) ≠ 261) (h994.symm.trans wrong)
    · subst row
      have wrong : D 994 = 495 := ok (994, 495) (by decide)
      exact (by decide : (0 : Nat) ≠ 495) (h994.symm.trans wrong)
  have no349 : D 349 ≠ 1854 := by
    intro h
    obtain ⟨row, chosen, ok⟩ := B.support349 h
    simp only [carriers349, List.mem_cons, List.not_mem_nil, or_false] at chosen
    rcases chosen with choice | choice
    · subst row
      exact no733 (ok (733, 0) (by decide))
    · subst row
      have hs : D 1073 = 0 := ok (1073, 0) (by decide)
      exact (capShort 1071 1073 (by decide) (by decide) (by decide)
        (by decide) (by decide) h1071 hs) short1
  have no778 : D 778 ≠ 263 := by
    intro h
    obtain ⟨row, chosen, ok⟩ := B.support778 h
    simp only [carriers778, List.mem_cons, List.not_mem_nil, or_false] at chosen
    rcases chosen with choice | choice | choice | choice | choice
    · subst row
      exact no733 (ok (733, 0) (by decide))
    · subst row
      exact no733 (ok (733, 0) (by decide))
    · subst row
      have hs : D 993 = 0 := ok (993, 0) (by decide)
      exact (capShort 993 994 (by decide) (by decide) (by decide)
        (by decide) (by decide) hs h994) short1
    · subst row
      exact no733 (ok (733, 0) (by decide))
    · subst row
      exact no733 (ok (733, 0) (by decide))
  exact ⟨no255, no349, no778⟩

end W102.NativeForest733

#print axioms W102.NativeForest733.carrier_disjunction_exclusions
