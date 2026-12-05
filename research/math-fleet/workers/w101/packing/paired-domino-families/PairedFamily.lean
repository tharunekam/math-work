import Init

/-!
An explicit family of squares tiled by distinct oblongs. A rectangle of
size 2kt by 4kt splits into oblongs with labels 2kt−1 and 2kt.
The ten domino scales are 1, 2, 4, 5, 6, 8, 11, 14, 17, and 20.
-/

namespace W101PairedFamily

inductive Tag where
  | p20Odd
  | p20Even
  | p4Odd
  | p4Even
  | p8Odd
  | p8Even
  | p14Odd
  | p14Even
  | p17Odd
  | p17Even
  | p11Odd
  | p11Even
  | p6Odd
  | p6Even
  | p5Odd
  | p5Even
  | p1Odd
  | p1Even
  | p2Odd
  | p2Even
  deriving DecidableEq

structure Rectangle where
  label : Nat
  x : Nat
  y : Nat
  width : Nat
  height : Nat

def piece (t : Nat) : Tag → Rectangle
  | .p20Odd => ⟨40 * t - 1, 0, 0, 40 * t - 1, 40 * t⟩
  | .p20Even => ⟨40 * t, 40 * t - 1, 0, 40 * t + 1, 40 * t⟩
  | .p4Odd => ⟨8 * t - 1, 80 * t, 0, 8 * t - 1, 8 * t⟩
  | .p4Even => ⟨8 * t, 88 * t - 1, 0, 8 * t + 1, 8 * t⟩
  | .p8Odd => ⟨16 * t - 1, 80 * t, 8 * t, 16 * t, 16 * t - 1⟩
  | .p8Even => ⟨16 * t, 80 * t, 24 * t - 1, 16 * t, 16 * t + 1⟩
  | .p14Odd => ⟨28 * t - 1, 0, 40 * t, 28 * t, 28 * t - 1⟩
  | .p14Even => ⟨28 * t, 0, 68 * t - 1, 28 * t, 28 * t + 1⟩
  | .p17Odd => ⟨34 * t - 1, 28 * t, 40 * t, 34 * t - 1, 34 * t⟩
  | .p17Even => ⟨34 * t, 62 * t - 1, 40 * t, 34 * t + 1, 34 * t⟩
  | .p11Odd => ⟨22 * t - 1, 28 * t, 74 * t, 22 * t - 1, 22 * t⟩
  | .p11Even => ⟨22 * t, 50 * t - 1, 74 * t, 22 * t + 1, 22 * t⟩
  | .p6Odd => ⟨12 * t - 1, 72 * t, 74 * t, 12 * t - 1, 12 * t⟩
  | .p6Even => ⟨12 * t, 84 * t - 1, 74 * t, 12 * t + 1, 12 * t⟩
  | .p5Odd => ⟨10 * t - 1, 72 * t, 86 * t, 10 * t - 1, 10 * t⟩
  | .p5Even => ⟨10 * t, 82 * t - 1, 86 * t, 10 * t + 1, 10 * t⟩
  | .p1Odd => ⟨2 * t - 1, 92 * t, 86 * t, 2 * t - 1, 2 * t⟩
  | .p1Even => ⟨2 * t, 94 * t - 1, 86 * t, 2 * t + 1, 2 * t⟩
  | .p2Odd => ⟨4 * t - 1, 92 * t, 88 * t, 4 * t, 4 * t - 1⟩
  | .p2Even => ⟨4 * t, 92 * t, 92 * t - 1, 4 * t, 4 * t + 1⟩

def Contains (r : Rectangle) (x y : Nat) : Prop :=
  r.x ≤ x ∧ x < r.x + r.width ∧ r.y ≤ y ∧ y < r.y + r.height

def classify (t x y : Nat) : Tag :=
  if y < 40 * t then
    if x < 80 * t then
      if x < 40 * t - 1 then
        .p20Odd
      else
        .p20Even
    else
      if y < 8 * t then
        if x < 88 * t - 1 then
          .p4Odd
        else
          .p4Even
      else
        if y < 24 * t - 1 then
          .p8Odd
        else
          .p8Even
  else
    if x < 28 * t then
      if y < 68 * t - 1 then
        .p14Odd
      else
        .p14Even
    else
      if y < 74 * t then
        if x < 62 * t - 1 then
          .p17Odd
        else
          .p17Even
      else
        if x < 72 * t then
          if x < 50 * t - 1 then
            .p11Odd
          else
            .p11Even
        else
          if y < 86 * t then
            if x < 84 * t - 1 then
              .p6Odd
            else
              .p6Even
          else
            if x < 92 * t then
              if x < 82 * t - 1 then
                .p5Odd
              else
                .p5Even
            else
              if y < 88 * t then
                if x < 94 * t - 1 then
                  .p1Odd
                else
                  .p1Even
              else
                if y < 92 * t - 1 then
                  .p2Odd
                else
                  .p2Even

theorem shape (t : Nat) (ht : 0 < t) (p : Tag) :
    let r := piece t p
    (r.width = r.label ∧ r.height = r.label + 1) ∨
      (r.width = r.label + 1 ∧ r.height = r.label) := by
  cases p <;> simp only [piece] <;>
    first
    | (left; constructor <;> first | trivial | omega)
    | (right; constructor <;> first | trivial | omega)

theorem bounds (t : Nat) (ht : 0 < t) (p : Tag) :
    let r := piece t p
    r.x + r.width ≤ 96 * t ∧ r.y + r.height ≤ 96 * t := by
  cases p <;> simp only [piece] <;> omega

set_option maxHeartbeats 5000000 in
theorem labels_distinct (t : Nat) (ht : 0 < t) (p q : Tag)
    (h : (piece t p).label = (piece t q).label) : p = q := by
  cases p <;> cases q <;> first | rfl | (simp only [piece] at h; omega)

theorem covered (t : Nat) (ht : 0 < t) (x y : Nat) (hx : x < 96 * t) (hy : y < 96 * t) :
    ∃ p, Contains (piece t p) x y := by
  by_cases h2 : y < 40 * t
  · by_cases h4 : x < 80 * t
    · by_cases h6 : x < 40 * t - 1
      · exact ⟨.p20Odd, by simp only [Contains, piece]; omega⟩
      · exact ⟨.p20Even, by simp only [Contains, piece]; omega⟩
    · by_cases h6 : y < 8 * t
      · by_cases h8 : x < 88 * t - 1
        · exact ⟨.p4Odd, by simp only [Contains, piece]; omega⟩
        · exact ⟨.p4Even, by simp only [Contains, piece]; omega⟩
      · by_cases h8 : y < 24 * t - 1
        · exact ⟨.p8Odd, by simp only [Contains, piece]; omega⟩
        · exact ⟨.p8Even, by simp only [Contains, piece]; omega⟩
  · by_cases h4 : x < 28 * t
    · by_cases h6 : y < 68 * t - 1
      · exact ⟨.p14Odd, by simp only [Contains, piece]; omega⟩
      · exact ⟨.p14Even, by simp only [Contains, piece]; omega⟩
    · by_cases h6 : y < 74 * t
      · by_cases h8 : x < 62 * t - 1
        · exact ⟨.p17Odd, by simp only [Contains, piece]; omega⟩
        · exact ⟨.p17Even, by simp only [Contains, piece]; omega⟩
      · by_cases h8 : x < 72 * t
        · by_cases h10 : x < 50 * t - 1
          · exact ⟨.p11Odd, by simp only [Contains, piece]; omega⟩
          · exact ⟨.p11Even, by simp only [Contains, piece]; omega⟩
        · by_cases h10 : y < 86 * t
          · by_cases h12 : x < 84 * t - 1
            · exact ⟨.p6Odd, by simp only [Contains, piece]; omega⟩
            · exact ⟨.p6Even, by simp only [Contains, piece]; omega⟩
          · by_cases h12 : x < 92 * t
            · by_cases h14 : x < 82 * t - 1
              · exact ⟨.p5Odd, by simp only [Contains, piece]; omega⟩
              · exact ⟨.p5Even, by simp only [Contains, piece]; omega⟩
            · by_cases h14 : y < 88 * t
              · by_cases h16 : x < 94 * t - 1
                · exact ⟨.p1Odd, by simp only [Contains, piece]; omega⟩
                · exact ⟨.p1Even, by simp only [Contains, piece]; omega⟩
              · by_cases h16 : y < 92 * t - 1
                · exact ⟨.p2Odd, by simp only [Contains, piece]; omega⟩
                · exact ⟨.p2Even, by simp only [Contains, piece]; omega⟩

theorem classify_of_contains (t : Nat) (ht : 0 < t) (p : Tag) (x y : Nat)
    (hp : Contains (piece t p) x y) : classify t x y = p := by
  cases p
  case p20Odd =>
    simp only [Contains, piece] at hp
    unfold classify
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  case p20Even =>
    simp only [Contains, piece] at hp
    unfold classify
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]
  case p4Odd =>
    simp only [Contains, piece] at hp
    unfold classify
    rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  case p4Even =>
    simp only [Contains, piece] at hp
    unfold classify
    rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
  case p8Odd =>
    simp only [Contains, piece] at hp
    unfold classify
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  case p8Even =>
    simp only [Contains, piece] at hp
    unfold classify
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  case p14Odd =>
    simp only [Contains, piece] at hp
    unfold classify
    rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  case p14Even =>
    simp only [Contains, piece] at hp
    unfold classify
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
  case p17Odd =>
    simp only [Contains, piece] at hp
    unfold classify
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  case p17Even =>
    simp only [Contains, piece] at hp
    unfold classify
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
  case p11Odd =>
    simp only [Contains, piece] at hp
    unfold classify
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  case p11Even =>
    simp only [Contains, piece] at hp
    unfold classify
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
  case p6Odd =>
    simp only [Contains, piece] at hp
    unfold classify
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  case p6Even =>
    simp only [Contains, piece] at hp
    unfold classify
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
  case p5Odd =>
    simp only [Contains, piece] at hp
    unfold classify
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  case p5Even =>
    simp only [Contains, piece] at hp
    unfold classify
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
  case p1Odd =>
    simp only [Contains, piece] at hp
    unfold classify
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
  case p1Even =>
    simp only [Contains, piece] at hp
    unfold classify
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
  case p2Odd =>
    simp only [Contains, piece] at hp
    unfold classify
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  case p2Even =>
    simp only [Contains, piece] at hp
    unfold classify
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem exact_cover (t : Nat) (ht : 0 < t) (x y : Nat) (hx : x < 96 * t) (hy : y < 96 * t) :
    ∃ p, Contains (piece t p) x y ∧ ∀ q, Contains (piece t q) x y → q = p := by
  obtain ⟨p, hp⟩ := covered t ht x y hx hy
  exact ⟨p, hp, fun q hq => (classify_of_contains t ht q x y hq).symm.trans
    (classify_of_contains t ht p x y hp)⟩

#print axioms shape
#print axioms bounds
#print axioms labels_distinct
#print axioms exact_cover

end W101PairedFamily
