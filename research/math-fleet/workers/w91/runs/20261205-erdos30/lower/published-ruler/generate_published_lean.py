"""Generate one kernel-checkable module per selected published coordinate line."""

from hashlib import sha256
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPECTED = {
    606: "d5d3846b4080cac0f5eee49d651745c647b81b037d16e9b2fe265523ae986c01",
    1312: "ddf80518a7d830890d247f9ef5253975799bfa92de7e259672f23156a0802bab",
    2046: "a2366a8c41d4f883beb3ef98dbbd7676117bd3ee78cb483ad9a9ad8f68c71de5",
}


def generate(size, expected):
    raw = (HERE / f"ruler-{size}.txt").read_bytes()
    assert sha256(raw).hexdigest() == expected
    header, coords = raw.split(b":")
    n, length = map(int, header.split())
    assert n == size
    shifted = [int(x) + 1 for x in coords.split()]
    assert len(shifted) == n and shifted[0] == 1 and shifted[-1] == length + 1
    m = isqrt(length) + 1
    a = m.bit_length() - 1
    c = n-m-1
    assert (m-1)**2 < length+1 <= m*m and 2**a <= m < 2**(a+1)
    lines = [", ".join(map(str, shifted[i:i+12])) for i in range(0, n, 12)]
    literal = "[\n  " + ",\n  ".join(lines) + "]"
    return f"""import DyadicDropCount
import RowSidonCertificate
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-! The {n}-mark integer ruler is by Tomas Rokicki and Gil Dogon.
The published coordinates run from 0 through {length}. Each entry here is shifted by one.
The coordinate source is https://cube20.org/golomb/rulers-all-{n//1000:02d}.zip. -/

namespace W91.RokickiDogon{n}

open W91.ExactDoublingObstruction W91.RowSidonCertificate

set_option maxRecDepth 200000
set_option maxHeartbeats 30000000

private def marks : List ℕ := {literal}

private theorem sidon_marks : IsSidon (marks.toFinset : Set ℕ) :=
  sidon_of_rows (xs := marks) (by decide +kernel)

theorem square_surplus : {n} ≤ squareSize {m} := by
  have hchain : marks.IsChain (· < ·) := by decide +kernel
  have hnodup : marks.Nodup := (List.isChain_iff_pairwise.mp hchain).nodup
  exact interval_of_sidon marks ({m}^2) hnodup (by decide +kernel) sidon_marks

/-- On this specific orbit some strict doubling drop has magnitude at least {c+1}. -/
theorem drop_of_magnitude_{c+1} :
    ∃ j < {a+2}, squareSize (2*(2^j*{m}))+{c} < 2*squareSize (2^j*{m}) :=
  W91.DyadicDropCount.shell_witness {a} {m} {c} (by decide) (by decide) square_surplus

end W91.RokickiDogon{n}
"""


def main():
    for size, expected in EXPECTED.items():
        (HERE / f"RokickiDogon{size}.lean").write_text(generate(size, expected))


if __name__ == "__main__":
    main()
