import Mathlib

namespace Mordell82

/-- The real and irrational coefficients of (h + k√82)(b + √82)³. -/
def boxRe (b h k : ℤ) : ℤ :=
  h * (b ^ 3 + 246 * b) + 82 * k * (3 * b ^ 2 + 82)

def boxIm (b h k : ℤ) : ℤ :=
  h * (3 * b ^ 2 + 82) + k * (b ^ 3 + 246 * b)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem box_checked : ∀ ai : Fin 19, ∀ bi : Fin 9,
    let a : ℤ := (ai.val : ℤ) - 9
    let b : ℤ := (bi.val : ℤ) - 4
    a ≠ 0 → 2 * |b| ≤ |a| → a ∣ b ^ 2 - 82 →
    (a = 1 ∨ a = -1) ∨
      ∀ ki : Fin 13, ∀ hi : Fin 123,
        let k : ℤ := (ki.val : ℤ) - 6
        let h : ℤ := (hi.val : ℤ) - 61
        ¬ (|h ^ 2 - 82 * k ^ 2| = |a ^ 3| ∧
          a ^ 3 ∣ boxRe b h k ∧ a ^ 3 ∣ boxIm b h k) := by
  decide +kernel

theorem reduced_form_box (a b h k : ℤ)
    (ha : a ≠ 0) (ha9 : |a| ≤ 9) (hb : 2 * |b| ≤ |a|)
    (hd : a ∣ b ^ 2 - 82) (hk : |k| ≤ 6) (hh : |h| ≤ 61)
    (hn : |h ^ 2 - 82 * k ^ 2| = |a ^ 3|)
    (hr : a ^ 3 ∣ boxRe b h k) (hi : a ^ 3 ∣ boxIm b h k) :
    a = 1 ∨ a = -1 := by
  have ba := abs_le.mp ha9
  have bb : |b| ≤ 4 := by omega
  have bb' := abs_le.mp bb
  have bk := abs_le.mp hk
  have bh := abs_le.mp hh
  let ai : Fin 19 := ⟨(a + 9).toNat, by omega⟩
  let bi : Fin 9 := ⟨(b + 4).toNat, by omega⟩
  let ki : Fin 13 := ⟨(k + 6).toNat, by omega⟩
  let hi' : Fin 123 := ⟨(h + 61).toNat, by omega⟩
  have ea : (ai.val : ℤ) - 9 = a := by dsimp [ai]; omega
  have eb : (bi.val : ℤ) - 4 = b := by dsimp [bi]; omega
  have ek : (ki.val : ℤ) - 6 = k := by dsimp [ki]; omega
  have eh : (hi'.val : ℤ) - 61 = h := by dsimp [hi']; omega
  have cert := box_checked ai bi
  dsimp only at cert
  rw [ea, eb] at cert
  rcases cert ha hb hd with pos | neg
  · exact pos
  · have bad := neg ki hi'
    dsimp only at bad
    rw [ek, eh] at bad
    exact (bad ⟨hn, hr, hi⟩).elim

end Mordell82
