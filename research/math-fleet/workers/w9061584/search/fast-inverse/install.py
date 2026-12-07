#!/usr/bin/env python3
"""Install a locally checked natural-number CRT inverse on the ordinary W84 backend."""
from pathlib import Path
import sys

root = Path(sys.argv[1])
ev = root/"Evaluator.lean"
src = ev.read_text()
lo = src.index("def crtCheck (")
hi = src.index("/-- The continuation accepts",lo)
ev.write_text(src[:lo] + "/-- The following coefficients are nonnegative magnitudes with alternating sign.\nThe returned residue is checked by a modular multiplication before it is used. -/\ndef inverseSteps (modulus : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ\n  | 0, _, _, _, _, _ => 0\n  | f+1, r, v, a, b, neg =>\n    if v = 0 then\n      if neg then a % modulus else (modulus - a % modulus) % modulus\n    else inverseSteps modulus f v (r%v) b (a + (r/v)*b) (!neg)\n\ndef negativeInverseResidue (x modulus : ℕ) : ℕ :=\n  inverseSteps modulus 128 modulus (x%modulus) 0 1 true\n\ndef crtCheck (a s g m lo top modl : ℕ) (ds : List ℕ) : Bool :=\n  let x := 2*a/g\n  let inv := negativeInverseResidue x modl\n  if (x*inv+1)%modl = 0 then\n    ds.all fun δ =>\n      let r := ((δ/g)*inv)%modl\n      residueScan a s δ m lo top modl 18 (if r=0 then modl else r)\n  else false\n\n" + src[hi:])
cr = root/"CRTSound.lean"
src = cr.read_text()
start = src.index("theorem crtCheck_hit {")
cut = src.index("  cases hcheck : crtCheck",start)
end = src.index("\nend W9061584.Search",cut)
hp = "hpass " if "(hpass : residualOK" in src[start:cut] else ""
body = """  cases hcheck : crtCheck a s g m lo top (s/g) ds with
  | false => rfl
  | true =>
    unfold crtCheck at hcheck
    split at hcheck
    next hu =>
      have hmem := List.all_eq_true.mp hcheck δ hδ
      have hcon := checked_cofactor_mod hu (divided_cofactor hs hg hdiv hsigma)
      rw [←hcon] at hmem
      obtain ⟨k,hk⟩ := congruence_start R (s/g) hr
      have hfalse := residueScan_hit htop """ + hp + """hT 18 _ k hk
      exact False.elim (by simp [hfalse] at hmem)
    next => contradiction
"""
cr.write_text(src[:start] + "/-- The actual target equality remains valid after cancelling the prefix gcd. -/\ntheorem divided_cofactor {s x δ R T g : ℕ} (hs : 0 < s) (hg : g = Nat.gcd s x)\n    (hd : g ∣ δ) (he : s*T = x*R+δ) :\n    (s/g)*T = (x/g)*R + δ/g := by\n  have hps : g ∣ s := by rw [hg]; exact Nat.gcd_dvd_left _ _\n  have hpx : g ∣ x := by rw [hg]; exact Nat.gcd_dvd_right _ _\n  have hpos : 0 < g := by rw [hg]; exact Nat.gcd_pos_of_pos_left _ hs\n  have h1 : g*(s/g) = s := by simpa only [Nat.mul_comm] using Nat.div_mul_cancel hps\n  have h2 : g*(x/g) = x := by simpa only [Nat.mul_comm] using Nat.div_mul_cancel hpx\n  have h3 : g*(δ/g) = δ := by simpa only [Nat.mul_comm] using Nat.div_mul_cancel hd\n  apply Nat.eq_of_mul_eq_mul_left hpos\n  calc\n    g*((s/g)*T) = (g*(s/g))*T := by ring\n    _ = x*R+δ := by simpa only [h1] using he\n    _ = g*((x/g)*R + δ/g) := by rw [Nat.mul_add,←Nat.mul_assoc,h2,h3]\n\n/-- Only the checked residue property is needed; an incorrect returned inverse\nmakes the executable reject the purported exhaustion. -/\ntheorem checked_cofactor_mod {x M e R T u : ℕ} (hu : (x*u+1)%M = 0)\n    (he : M*T = x*R+e) : R%M = (e*u)%M := by\n  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hu\n  have h : R+M*(u*T) = e*u+M*(k*R) := by\n    calc\n      R+M*(u*T) = R+u*(M*T) := by ring\n      _ = e*u+(x*u+1)*R := by rw [he]; ring\n      _ = e*u+M*(k*R) := by rw [hk]; ring\n  have hmod := congrArg (fun v : ℕ => v%M) h\n  simpa only [Nat.add_mul_mod_self_left] using hmod\n\n" + src[start:cut] + body + src[end:])

# The lifted denominator remains sound by the same checked unit identity.
two = root/"TwoBudget.lean"
if two.is_file():
    ts = two.read_text()
    st = ts.index("theorem crtCheck_hit_with_denominator")
    aa = ts.index("  cases hx : crtCheck",st)
    bb = ts.index("/-- Use the genuine odd-prime factorization",aa)
    arg = "hpass " if "(hpass : residualOK" in ts[st:aa] else ""
    replacement = """  cases hx : crtCheck a s g m lo top (den/g) ds with
  | false => rfl
  | true =>
    unfold crtCheck at hx
    split at hx
    next hu =>
      have hmem := List.all_eq_true.mp hx δ hd
      have hcon := checked_cofactor_mod hu (divided_cofactor hden hg hdiv hEq)
      rw [←hcon] at hmem
      obtain ⟨k,hk⟩ := congruence_start R (den/g) hr
      have hf := residueScan_hit htop """ + arg + """hT 18 _ k hk
      exact False.elim (by simp [hf] at hmem)
    next => contradiction

"""
    two.write_text(ts[:aa] + replacement + ts[bb:])
