#!/usr/bin/env python3
"""Reproduce the second H3 prefix repair from the exact first prefix-repair bytes."""
import hashlib
from pathlib import Path

root = Path(__file__).resolve().parent
prior = root.parent / "e64-h3-prefix-review"
contracts = {
    "Candidate.lean": ("b4a7c0df7a4fd086c740fe8f10321dd604b63bc26e2b8e10c767baa2a36404a4",
                       "944677081cafb6f018a721350077fc05dde9f57ac9c85505421d32467629820a"),
    "PrefixDiagnostic.lean": ("bad258ed67b45e74e253bed13df327409279e1ba3eeab58ac06af04065c19411",
                              "74e81e5d2666d49db5cd33e554dcaff1fb05a4637c6ff656e418ae550d44f8f9")
}
edits = [
    ("have mem : w ∈ (Finset.univ : Finset (Fin board.size)).map real.name := by",
     "have mem : w ∈ (Finset.univ : Finset (Fin board.diagram.size)).map real.name := by", 2),
    ("have covers : ∀ u ∈ (Finset.univ : Finset (Fin board.size)), ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w := by",
     "have covers : ∀ u ∈ (Finset.univ : Finset (Fin board.diagram.size)), ∀ w, G.Adj (real.name u) w → ∃ j, real.name j = w := by", 1),
    ("  exact Classical.byContradiction (fun closed : ¬ Excluded n b => noLive closed)",
     "  intro V _ G _ a b rules maximal realization\n  apply noLive\n  intro excluded\n  exact excluded (V := V) G rules maximal realization", 1)
]
def digest(raw):
    return hashlib.sha256(raw).hexdigest()
for name, (before, after) in contracts.items():
    raw = (prior / name).read_bytes()
    assert digest(raw) == before, (name, digest(raw))
    src = raw.decode("utf-8")
    text = src
    for old, new, count in edits:
        assert text.count(old) == count, (name, old, text.count(old))
        text = text.replace(old, new)
    result = text.encode("utf-8")
    assert digest(result) == after, (name, digest(result))
    assert result == (root / name).read_bytes(), name
    if name == "Candidate.lean":
        marker = "namespace W402.LongestPath.Fixed.LocalCertificate.ForcedWire.Spanning21"
        assert marker in src
        assert text.endswith(src[src.index(marker):])
    print(name, len(result), digest(result))
print("Exact repairs reproduced; entire order-21 certificate and theorem suffix unchanged.")
