#!/usr/bin/env python3
"""Reject cofactors sharing a prime below their canonical least-prime bound."""
from pathlib import Path
import sys

base=Path(sys.argv[1])
def change(name, substitutions):
    path=base/(name+".lean")
    s=path.read_text()
    for a,b,expected in substitutions:
        if s.count(a) != expected:
            raise ValueError(f"{name}: expected {expected} occurrences of {a!r}")
        s=s.replace(a,b)
    path.write_text(s)
change("Evaluator", [
    ("def residueScan (","/-- All prime divisors of the selected product are strictly smaller than lo. -/\ndef lowProduct (lo : ℕ) : ℕ :=\n  if 97 < lo then 2305567963945518424753102147331756070 else\n  if 53 < lo then 32589158477190044730 else\n  if 37 < lo then 7420738134810 else\n  if 23 < lo then 223092870 else\n  if 13 < lo then 30030 else\n  if 7 < lo then 210 else\n  if 3 < lo then 6 else\n  1\n\ndef residualOK (lo r : ℕ) : Bool := decide (Nat.gcd r (lowProduct lo) = 1)\n\ndef residueScan (",1),
    ("    tailReject m r ((2*a*r+δ)/s) lo &&","    (!residualOK lo r || tailReject m r ((2*a*r+δ)/s) lo) &&",1)])
(base/"LowProductSound.lean").write_text("import W9061584.Evaluator\nimport W9061584.OrderedTail\n\nnamespace W9061584.Search\n\nprivate theorem factor_bound {p b : ℕ} (hp : p.Prime) (ts : List ℕ)\n    (hc : ts.all (fun t => decide (0 < t ∧ t ≤ b)) = true) (hd : p ∣ ts.prod) :\n    p ≤ b := by\n  induction ts with\n  | nil => exact False.elim (hp.not_dvd_one hd)\n  | cons t ts ih =>\n    rw [List.prod_cons] at hd\n    rcases hp.dvd_mul.mp hd with ht | hts\n    · have ht' := of_decide_eq_true (List.all_eq_true.mp hc t (by simp))\n      exact (Nat.le_of_dvd ht'.1 ht).trans ht'.2\n    · apply ih _ hts\n      exact List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp hc x (by simp [hx]))\n\nprivate theorem lowProduct_bound {lo p : ℕ} (hp : p.Prime) (h : p ∣ lowProduct lo) :\n    p < lo := by\n  unfold lowProduct at h\n  split at h\n  next hh =>\n    have hq := factor_bound (b := 97) hp [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97] (by decide +kernel) h\n    omega\n  split at h\n  next hh =>\n    have hq := factor_bound (b := 53) hp [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53] (by decide +kernel) h\n    omega\n  split at h\n  next hh =>\n    have hq := factor_bound (b := 37) hp [2,3,5,7,11,13,17,19,23,29,31,37] (by decide +kernel) h\n    omega\n  split at h\n  next hh =>\n    have hq := factor_bound (b := 23) hp [2,3,5,7,11,13,17,19,23] (by decide +kernel) h\n    omega\n  split at h\n  next hh =>\n    have hq := factor_bound (b := 13) hp [2,3,5,7,11,13] (by decide +kernel) h\n    omega\n  split at h\n  next hh =>\n    have hq := factor_bound (b := 7) hp [2,3,5,7] (by decide +kernel) h\n    omega\n  split at h\n  next hh =>\n    have hq := factor_bound (b := 3) hp [2,3] (by decide +kernel) h\n    omega\n  exact False.elim (hp.not_dvd_one h)\n\ntheorem TailFactors.residualOK {lo m r z : ℕ} (h : TailFactors lo m r z) :\n    W9061584.Search.residualOK lo r = true := by\n  unfold W9061584.Search.residualOK\n  apply decide_eq_true\n  by_contra ne\n  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ne\n  have hr := hd.trans (Nat.gcd_dvd_left _ _)\n  have hm := hd.trans (Nat.gcd_dvd_right _ _)\n  exact h.small_prime_free hp (lowProduct_bound hp hm) hr\n\nend W9061584.Search\n")
change("CRTSound", [
    ("    (hT : tailReject m R","    (hpass : residualOK lo R = true)\n    (hT : tailReject m R",2),
    ("simp [residueScan, hb, hT]","simp [residueScan, hb, hpass, hT]",1),
    ("residueScan_hit htop hT","residueScan_hit htop hpass hT",1)])
verify = (base/"VerifySound.lean").read_text()
if "import W9061584.TwoBudget" in verify:
    change("TwoBudget", [
        ("import W9061584.CRTSound","import W9061584.CRTSound\nimport W9061584.LowProductSound",1),
        ("    (hT : tailReject m R ((2*a*R+δ)/s) lo = false) :",
         "    (hpass : residualOK lo R = true)\n    (hT : tailReject m R ((2*a*R+δ)/s) lo = false) :",1),
        ("residueScan_hit htop hT 18","residueScan_hit htop hpass hT 18",1),
        ("htop newEq hT","htop newEq (TailFactors.residualOK tail) hT",1),
        ("htop hEq hT","htop hEq (TailFactors.residualOK tail) hT",1)])
else:
    change("VerifySound", [
        ("import W9061584.CRTSound","import W9061584.CRTSound\nimport W9061584.LowProductSound",1),
        ("hdg hr ht hsig htail","hdg hr ht hsig (TailFactors.residualOK tail) htail",1)])
