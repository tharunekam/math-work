import W251Complement
import W251Six

/-! # Encoding a six-vertex triple system and its fifteen four-vertex restrictions -/

namespace W251Encode

open W251Six

/-- The binary digits are written least significant first. -/
def pack : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + 2 * pack bs

theorem pack_lt (l : List ℕ) (hl : ∀ b ∈ l, b ≤ 1) : pack l < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have ha := hl a (by simp)
    have hrest := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    simp only [pack, List.length_cons, pow_succ]
    omega

private theorem bit_succ (m i : ℕ) : bit m (i + 1) = bit (m / 2) i := by
  simp only [bit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ']

theorem bit_pack (l : List ℕ) (hl : ∀ b ∈ l, b ≤ 1) (i : ℕ) :
    bit (pack l) i = l[i]?.getD 0 := by
  induction l generalizing i with
  | nil => simp [pack, bit, Nat.shiftRight_eq_div_pow]
  | cons a l ih =>
    have ha := hl a (by simp)
    have hr : ∀ b ∈ l, b ≤ 1 := fun b hb => hl b (List.mem_cons_of_mem _ hb)
    cases i with
    | zero =>
      change bit (a + 2 * pack l) 0 = a
      simp only [bit, Nat.shiftRight_zero, Nat.and_one_is_mod]
      omega
    | succ i =>
      change bit (a + 2 * pack l) (i + 1) = l[i]?.getD 0
      rw [bit_succ, show (a + 2 * pack l) / 2 = pack l by omega]
      exact ih hr i

def toVertex (a : ℕ) : Fin 6 := ⟨a % 6, Nat.mod_lt _ (by decide)⟩

def tripleSet (t : ℕ × ℕ × ℕ) : Finset (Fin 6) :=
  {toVertex t.1, toVertex t.2.1, toVertex t.2.2}

def edgeDigit (H : Finset (Finset (Fin 6))) (t : ℕ × ℕ × ℕ) : ℕ :=
  if tripleSet t ∈ H then 1 else 0

def encode (H : Finset (Finset (Fin 6))) : ℕ :=
  pack (triples.map (edgeDigit H))

private theorem digits_binary (H : Finset (Finset (Fin 6))) :
    ∀ b ∈ triples.map (edgeDigit H), b ≤ 1 := by
  intro b hb
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hb
  unfold edgeDigit
  split <;> omega

theorem encode_lt (H : Finset (Finset (Fin 6))) : encode H < 2 ^ 20 := by
  simpa only [encode, List.length_map, show triples.length = 20 from rfl] using
    pack_lt (triples.map (edgeDigit H)) (digits_binary H)

/-- The underlying vertex set of a coordinate in the triple list. -/
def faceAt (i : ℕ) : Finset (Fin 6) := tripleSet (triples[i]?.getD (0, 0, 0))

theorem bit_encode (H : Finset (Finset (Fin 6))) (i : ℕ) (hi : i < triples.length) :
    bit (encode H) i = if faceAt i ∈ H then 1 else 0 := by
  rw [encode, bit_pack _ (digits_binary H)]
  have hlookup : triples[i]? = some triples[i] := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  simp only [List.getElem?_map, hlookup, Option.map_some, Option.getD_some, edgeDigit, faceAt]

private theorem coordinate_lookup :
    ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
      edgeIndex a.val b.val c.val < triples.length ∧
        faceAt (edgeIndex a.val b.val c.val) = {a, b, c} := by
  decide +kernel

/-- The mask edge predicate agrees with membership for any ordering of a triple. -/
theorem edge_encode (H : Finset (Finset (Fin 6))) (a b c : Fin 6)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    edge (encode H) a.val b.val c.val = if ({a, b, c} : Finset (Fin 6)) ∈ H then 1 else 0 := by
  obtain ⟨hi, hset⟩ := coordinate_lookup a b c hab hac hbc
  rw [edge, bit_encode H _ hi, hset]

private theorem card_filter_list {α : Type*} [DecidableEq α] (H : Finset α)
    (l : List α) (hl : l.Nodup) :
    (l.toFinset.filter (· ∈ H)).card = (l.map (fun x => if x ∈ H then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    by_cases h : a ∈ H
    · simp [Finset.filter_insert, h, ha, ih hl, Nat.add_comm]
    · simp [Finset.filter_insert, h, ih hl]

private theorem induced_filter (H : Finset (Finset (Fin 6)))
    (hH : H ⊆ Finset.univ.powersetCard 3) (S : Finset (Fin 6)) :
    H.hypergraphInduce S = (S.powersetCard 3).filter (· ∈ H) := by
  ext e
  simp only [Finset.hypergraphInduce, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨he, hsub⟩
    exact ⟨⟨hsub, (Finset.mem_powersetCard.mp (hH he)).2⟩, he⟩
  · rintro ⟨⟨hsub, _⟩, he⟩
    exact ⟨he, hsub⟩

/-- Each guard uses the four distinct faces of a four-element set. -/
private theorem guards_correct :
    quadrupleIndices.all (fun (i, j, k, l) => decide
      (i < triples.length ∧ j < triples.length ∧ k < triples.length ∧ l < triples.length ∧
        (faceAt i ∪ faceAt j).card = 4 ∧
        [faceAt i, faceAt j, faceAt k, faceAt l].Nodup ∧
        (faceAt i ∪ faceAt j).powersetCard 3 = [faceAt i, faceAt j, faceAt k, faceAt l].toFinset)) =
      true := by
  decide +kernel

theorem admissible_encode (H : Finset (Finset (Fin 6)))
    (hH : H ⊆ Finset.univ.powersetCard 3) (ha : W251Complement.AvoidsZeroThree H) :
    admissible (encode H) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨i, j, k, l⟩ hq
  obtain ⟨hi, hj, hk, hl, hs, hnd, hfaces⟩ :=
    of_decide_eq_true (List.all_eq_true.mp guards_correct (i, j, k, l) hq)
  have hsum : (H.hypergraphInduce (faceAt i ∪ faceAt j)).card =
      bit (encode H) i + bit (encode H) j + bit (encode H) k + bit (encode H) l := by
    rw [induced_filter H hH, hfaces, card_filter_list _ _ hnd,
      bit_encode H i hi, bit_encode H j hj, bit_encode H k hk, bit_encode H l hl]
    simp [Nat.add_assoc]
  obtain ⟨hn0, hn3⟩ := ha _ hs
  rw [hsum] at hn0 hn3
  simp [hn3] <;> omega

end W251Encode
