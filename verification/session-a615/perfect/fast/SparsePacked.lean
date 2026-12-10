import SparseTree

/-! A prefix code with a stored bit-width for the left child. The existing
checker still inspects the decoded tree, so no property of the external
encoder enters the proof. -/
namespace Cage70.Strip.Search

def unpack : ℕ → ℕ → Script
  | 0, _ => .done
  | d+1, n =>
    if n = 0 then .done else
    match n % 4 with
    | 0 => .close ((n >>> 2) - 1)
    | 1 => .derive ((n >>> 2) % 524288) (unpack d (n >>> 21))
    | 2 =>
      let v := (n >>> 2) % 128
      let f := (n >>> 9) % 64
      .fork (decide (35 ≤ v)) (Fin.ofNat 35 v)
        (if h : f < 35 then some ⟨f,h⟩ else none) (unpack d (n >>> 15))
    | _ =>
      let width := (n >>> 8) % 262144
      .takeChoice (Fin.ofNat 35 ((n >>> 2) % 64))
        (unpack d ((n >>> 26) % (1 <<< width)))
        (unpack d (n >>> (26 + width)))

end Cage70.Strip.Search
