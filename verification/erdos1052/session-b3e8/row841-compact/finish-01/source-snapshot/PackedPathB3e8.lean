import Init

/-!
# Natural-number encoding of opcode-one frontier paths

The leading hexadecimal digit 1 is the terminal sentinel. Low digits are
decoded first, so zero child indices retain their exact positions. Zero encodes
the absent frontier, while 1 encodes the present empty path.

Integration encoding: sess-20261214-0606-b3e8. The original path semantics and
frontier reconstruction retain sess-20261214-0600-9a73's authorship.
-/

namespace E1052SessionB3e8.PackedPath

def decode (n : Nat) : Option (List (Nat × Nat)) :=
  if h : 16 ≤ n then
    (decode (n / 16)).map ((1, n % 16) :: ·)
  else if n = 1 then some [] else none
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.lt_of_lt_of_le (by decide) h) (by decide)

end E1052SessionB3e8.PackedPath
