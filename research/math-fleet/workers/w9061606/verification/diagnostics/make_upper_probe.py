"""Build an isolated diagnostic of W96's weighted upper bound from a saved candidate."""
import argparse
import hashlib
from pathlib import Path


IMPORTS = """import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity"""
BUDGET = """class Budget : Prop where
  count_sq {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) (pos : 0 ∉ S)
    {x : ℕ} (hx : 0<x) : count S x ^ 2 ≤ 4*x
  capacity {S : Finset ℕ} (sid : IsSidon (S : Set ℕ)) (pos : 0 ∉ S)
    {H h : ℕ} (hH : 0<H) (hh : 0<h) (K : ℕ) :
    h^2 * (4^K * (count S H)^2 + mass (increment S H) K) ≤
      (4^K*(H+h)) * (h * count S (H*4^K) + h^2)
export Budget (count_sq capacity)
variable [budget : Budget]"""


def extract(source, start, stop):
    after_start = source.index(start)
    before_stop = source.index(stop, after_start + len(start))
    return source[after_start:before_stop].strip()


def build(source):
    body = extract(source, "private theorem two_sq", "/-- A dyadic outer population")
    body = body.replace("/--", "/-")
    for name in ("theorem band_square", "private theorem powers_band",
                 "theorem prefix_band_square", "theorem mark_weight_square"):
        body = body.replace(name, "include budget in\n" + name)
    return "\n\n".join((
        IMPORTS,
        "namespace UpperProbe\nopen Finset",
        extract(source, "def mass ", "end W96PeakHardy"),
        extract(source, "def count ", "theorem count_mono"),
        extract(source, "def increment ", "private theorem step_mono"),
        next(line for line in source.splitlines() if line.startswith("def weight ")),
        BUDGET,
        body,
        "#print axioms mark_weight_square\nend UpperProbe\n",
    ))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--expect-sha256", help="refuse a candidate with a different digest")
    options = parser.parse_args()
    raw = options.candidate.read_bytes()
    if options.expect_sha256 and hashlib.sha256(raw).hexdigest() != options.expect_sha256:
        parser.error("the candidate differs from the recorded proof revision")
    options.output.write_text(build(raw.decode("utf-8")), encoding="utf-8")
