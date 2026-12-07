import CompleteFibers

namespace Erdos203Work.PeriodicDiagonal.SmallCRT

set_option maxRecDepth 32768
set_option maxHeartbeats 0

abbrev Point (q : ℕ) := Fin q × Fin q

def selected : Fin 13 → AffineFiber :=
  ![fifteen 0, fifteen 1, fifteen 2, fifteen 4, fifteen 7,
    fifteen 8, fifteen 9, fifteen 10, fifteen 13,
    fourthExtras 0, fourthExtras 1, fourthExtras 3, fourthExtras 4]

def localOK (q : ℕ) (x : Point q) (i : Fin 13) : Bool :=
  let r := selected i
  let g := r.n.gcd q
  (r.a*x.1.val+r.b*x.2.val) % g == r.c % g

def mass {q s : ℕ} (tag : Point q → Fin s) (i : Fin s) : ℕ :=
  ((Finset.univ : Finset (Point q)).filter (fun p => tag p = i)).card

def labels16 : Fin 28 → ℕ :=
  ![21, 29, 48, 56, 130, 166, 230, 276, 305, 514, 515, 1680, 1936, 1944, 2000, 2008, 2704, 2768, 2960, 2968, 3586, 3587, 4226, 4262, 4290, 5776, 7056, 7064]
def weights16 : Fin 28 → ℕ :=
  ![12, 4, 12, 4, 24, 20, 4, 16, 16, 16, 16, 8, 9, 3, 3, 1, 12, 4, 6, 2, 16, 16, 4, 8, 4, 8, 6, 2]
def tag16 (x : Point 16) : Fin 28 :=
  (![![5, 8, 5, 2, 23, 8, 5, 3, 6, 8, 5, 2, 23, 8, 5, 2],
    ![9, 12, 10, 11, 9, 12, 10, 25, 9, 13, 10, 11, 9, 14, 10, 25],
    ![4, 7, 24, 0, 4, 7, 4, 0, 4, 7, 22, 1, 4, 7, 4, 0],
    ![21, 18, 20, 16, 21, 26, 20, 17, 21, 18, 20, 16, 21, 27, 20, 16],
    ![23, 8, 5, 2, 5, 8, 5, 2, 23, 8, 5, 2, 6, 8, 5, 3],
    ![9, 15, 10, 25, 9, 12, 10, 11, 9, 12, 10, 25, 9, 12, 10, 11],
    ![4, 7, 4, 1, 4, 7, 24, 0, 4, 7, 4, 0, 4, 7, 22, 0],
    ![21, 26, 20, 16, 21, 19, 20, 16, 21, 26, 20, 17, 21, 18, 20, 16],
    ![6, 8, 5, 2, 23, 8, 5, 3, 5, 8, 5, 2, 23, 8, 5, 2],
    ![9, 12, 10, 11, 9, 14, 10, 25, 9, 13, 10, 11, 9, 12, 10, 25],
    ![4, 7, 22, 0, 4, 7, 4, 0, 4, 7, 24, 1, 4, 7, 4, 0],
    ![21, 18, 20, 16, 21, 26, 20, 16, 21, 18, 20, 16, 21, 27, 20, 17],
    ![23, 8, 5, 2, 6, 8, 5, 2, 23, 8, 5, 2, 5, 8, 5, 3],
    ![9, 13, 10, 25, 9, 12, 10, 11, 9, 14, 10, 25, 9, 12, 10, 11],
    ![4, 7, 4, 1, 4, 7, 22, 0, 4, 7, 4, 0, 4, 7, 24, 0],
    ![21, 26, 20, 17, 21, 19, 20, 16, 21, 26, 20, 16, 21, 18, 20, 16]] : Fin 16 → Fin 16 → Fin 28) x.1 x.2

theorem tags16 : ∀ x : Point 16, ∀ i : Fin 13,
    (labels16 (tag16 x)).testBit i.val = localOK 16 x i := by decide

theorem counts16 : ∀ s : Fin 28, mass tag16 s = weights16 s := by decide

def labels9 : Fin 23 → ℕ :=
  ![521, 537, 633, 665, 1545, 1641, 1673, 1801, 1897, 1929, 4619, 4715, 4719, 4747, 5659, 5663, 5915, 5919, 6671, 6763, 6799, 7707, 7963]
def weights9 : Fin 23 → ℕ :=
  ![18, 6, 9, 3, 4, 6, 2, 2, 3, 1, 4, 3, 3, 2, 2, 2, 1, 1, 2, 3, 1, 2, 1]
def tag9 (x : Point 9) : Fin 23 :=
  (![![0, 1, 11, 0, 1, 19, 0, 3, 12],
    ![20, 2, 0, 10, 2, 0, 10, 2, 0],
    ![5, 17, 6, 5, 22, 4, 5, 16, 4],
    ![0, 1, 12, 0, 3, 11, 0, 1, 19],
    ![10, 2, 0, 18, 2, 0, 13, 2, 0],
    ![8, 14, 4, 8, 15, 4, 8, 21, 6],
    ![0, 3, 19, 0, 1, 12, 0, 1, 11],
    ![10, 2, 0, 13, 2, 0, 18, 2, 0],
    ![5, 21, 7, 5, 14, 9, 5, 15, 7]] : Fin 9 → Fin 9 → Fin 23) x.1 x.2

theorem tags9 : ∀ x : Point 9, ∀ i : Fin 13,
    (labels9 (tag9 x)).testBit i.val = localOK 9 x i := by decide

theorem counts9 : ∀ s : Fin 23, mass tag9 s = weights9 s := by decide

def labels5 : Fin 9 → ℕ :=
  ![495, 511, 1007, 1023, 3567, 3583, 4591, 4607, 8175]
def weights5 : Fin 9 → ℕ :=
  ![10, 2, 3, 1, 3, 1, 3, 1, 1]
def tag5 (x : Point 5) : Fin 9 :=
  (![![5, 2, 0, 0, 6],
    ![0, 1, 0, 0, 8],
    ![0, 0, 3, 4, 6],
    ![2, 0, 4, 1, 6],
    ![0, 4, 0, 2, 7]] : Fin 5 → Fin 5 → Fin 9) x.1 x.2

theorem tags5 : ∀ x : Point 5, ∀ i : Fin 13,
    (labels5 (tag5 x)).testBit i.val = localOK 5 x i := by decide

theorem counts5 : ∀ s : Fin 9, mass tag5 s = weights5 s := by decide

def common (a : Fin 28) (b : Fin 23) (c : Fin 9) : ℕ :=
  (labels16 a &&& labels9 b) &&& labels5 c

def compressedCount : ℕ :=
  ∑ a : Fin 28, weights16 a *
    (∑ b : Fin 23, weights9 b *
      (∑ c : Fin 9, weights5 c * (if common a b c = 0 then 0 else 1)))

theorem compressed_exact : compressedCount = 320976 := by decide

def compressedLift : ℕ :=
  ∑ a : Fin 28, weights16 a *
    (∑ b : Fin 23, weights9 b *
      (∑ c : Fin 9, weights5 c * (if common a b c = 0 then 33 else 253)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem compressed_lift_exact : compressedLift = 87721920 := by decide

theorem rows_valid : ∀ i : Fin 13, (selected i).Valid fourthModulus fourthResidue := by decide

theorem periods_split : ∀ i : Fin 13,
    let n := (selected i).n
    (n.gcd 16).Coprime (n.gcd 9) ∧
    ((n.gcd 16)*(n.gcd 9)).Coprime (n.gcd 5) ∧
    n = (n.gcd 16)*(n.gcd 9)*(n.gcd 5) := by decide

theorem mask_bound : ∀ a : Fin 28, labels16 a < 2^13 := by decide

end Erdos203Work.PeriodicDiagonal.SmallCRT
