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

/-- Little-endian fixed-width entries, independently checked by the tag and mass lemmas. -/
def labels16 (i : Fin 28) : ℕ :=
  (0xdcc6e42d210c28534209c06e025cc2e415a0a903ec1f40f30790348080c40413108a039814c08201c00c003a015 >>> (13*i.val)) % 8192

def weights16 (i : Fin 28) : ℕ :=
  (0x1018100404010201001018080c0080c060904040201008010281802030080c >>> (9*i.val)) % 512

def tag16 (x : Point 16) : Fin 28 :=
  let word := 0x8525585355852758d355060e4010e4058e4090e45a989ca9c95a989ca9a9195051151711506115178d375852558535585255010e40e0e4010e4058e4ca9895a9a9ca9c95a98911517115051951711506852558d3558527585355058e4010e4060e4090e45a989ca9895a989ca9e91950611517115051151785375852558d35585255010e40d8e4010e4060e4ca9c95a9a9ca9895a98911517115061951711505
  let entry := (word >>> (5*(16*x.1.val+x.2.val))) % 32
  ⟨entry % 28, Nat.mod_lt _ (by decide)⟩

theorem tags16 : ∀ x : Point 16, ∀ i : Fin 13,
    (labels16 (tag16 x)).testBit i.val = localOK 16 x i := by decide

theorem counts16 : ∀ s : Fin 28, mass tag16 s = weights16 s := by decide

/-- Little-endian fixed-width entries, independently checked by the tag and mass lemmas. -/
def labels9 (i : Fin 23) : ℕ :=
  (0x7c6fc37a8fd35e83ee3f71bb0fd86e51726f935c82cf127693849a24cd260914c89e4432209 >>> (13*i.val)) % 8192

def weights9 (i : Fin 23) : ℕ :=
  (0x40401018080201010080403018100203010080c04018240c12 >>> (9*i.val)) % 512

def tag9 (x : Point 9) : Fin 23 :=
  let word := 0x77952e29ea500a401340252c2060413180d5411e823900134029004a9840b1818101205258a6894025004a00a8c1826102c20
  let entry := (word >>> (5*(9*x.1.val+x.2.val))) % 32
  ⟨entry % 23, Nat.mod_lt _ (by decide)⟩

theorem tags9 : ∀ x : Point 9, ∀ i : Fin 13,
    (labels9 (tag9 x)).testBit i.val = localOK 9 x i := by decide

theorem counts9 : ∀ s : Fin 23, mass tag9 s = weights9 s := by decide

/-- Little-endian fixed-width entries, independently checked by the tag and mass lemmas. -/
def labels5 (i : Fin 9) : ℕ :=
  (0x1fef8ffc7bdbfedef1ff8fbc3fe1ef >>> (13*i.val)) % 8192

def weights5 (i : Fin 9) : ℕ :=
  (0x10080c02030080c040a >>> (9*i.val)) % 512

def tag5 (x : Point 5) : Fin 9 :=
  let word := 0x7204061402643008001060025
  let entry := (word >>> (4*(5*x.1.val+x.2.val))) % 16
  ⟨entry % 9, Nat.mod_lt _ (by decide)⟩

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
