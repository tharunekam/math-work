import AffineCodec

namespace W22Vega13.PolicyRadix
open AffineCodec QuadraticCertificate

/-- Little-endian bytes of a single literal. Per-policy framing makes each
random access independent of the rest of the tree. -/
def bytes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, v => (v % 256) :: bytes k (v / 256)

def invalid (m : ℕ) : Policy m :=
  ⟨0, 0, fun _ _ => 0, fun _ => ⟨0, []⟩, fun _ => ⟨0, []⟩⟩

def policy {m : ℕ} (forms : Fin m → Linear 13) (len val : ℕ) : Policy m :=
  match readPolicy forms (bytes len val) with
  | some (p, []) => p
  | _ => invalid m

end W22Vega13.PolicyRadix
