"""Generate the exact q7841 finite tree as ordinary kernel-checked Lean.

This is a source generator, not a proof checker.  It imports no computed
answer into Lean: every finite arithmetic statement is proved by
`decide +kernel`, and every final rational inequality is proved by norm_num.
"""
from __future__ import annotations

import hashlib
import importlib.util
import json
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).parent
BASE = HERE.parent
spec = importlib.util.spec_from_file_location("discovery", HERE / "discover.py")
d = importlib.util.module_from_spec(spec)
spec.loader.exec_module(d)
TREE = json.loads((HERE / "tree-budget-k256.json").read_text())["nodes"]
CERT = {n["index"]: n for n in json.loads((HERE / "finite-certificates.json").read_text())["nodes"]}


def fs(values):
    values = list(values)
    return "{" + ", ".join(str(x) for x in values) + "}" if values else "∅"


def pairs(values):
    return fs(f"({a}, {b})" for a, b in values)


def rat(value):
    v = F(value)
    return f"({v.numerator} / {v.denominator} : ℚ)"


def ors(count):
    return " | ".join("rfl" for _ in range(count))


def indent(text, spaces):
    return "\n".join(" " * spaces + line if line else line for line in text.splitlines())


COMMON = """{m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hN5 : 5 ∣ 2 ^ m + 1) (h32 : 32 ≤ m) (hs : 470461 ∣ 2 ^ m + 1)"""


def header(n):
    I, thr = fs(n["I"]), n["threshold"]
    return f"""set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
theorem w35_q7841_node_{n['index']} {COMMON}
    (hIP : ∀ p ∈ ({I} : Finset ℕ), p ∈ P)
    (hI : ∀ p ∈ P, p < {thr} → p ∈ ({I} : Finset ℕ)) : False := by
  classical
"""


def conditions(n):
    a = CERT[n["index"]]
    I, C, D, thr, c5 = fs(n["I"]), fs(a["C"]), pairs(a["D"]), n["threshold"], a["c5"]
    s = f"""  let I : Finset ℕ := {I}
  let C : Finset ℕ := {C}
  let D : Finset (ℕ × ℕ) := {D}
  have hIc : I ⊆ P := fun p hp => hIP p hp
  have hIs : ∀ p ∈ P, p < {thr} → p ∈ I := hI
  have hC : ∀ c ∈ C, c.Prime ∧ c ≠ 2 ∧ c ≠ 5 := by
    dsimp only [C]
    decide +kernel
  have hD : ∀ z ∈ D, z.1.Prime ∧ z.1 ≠ 2 ∧ z.1 ≠ 5 ∧
      z.2 ∈ I ∧ z.1 ∣ z.2 + 1 := by
    dsimp only [D, I]
    decide +kernel
  have hc5 : 5 ^ {c5} ∣ ∏ p ∈ I, (p + 1) := by
    dsimp only [I]
    decide +kernel
  let G0 : ℕ → Prop := fun p => p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    (p < {thr} → p ∈ I) ∧ (∀ c ∈ C, ¬ c * c ∣ p + 1) ∧
    (∀ z ∈ D, z.1 ∣ p + 1 → p = z.2) ∧
    (p ∉ I → ¬ 5 ^ (4 - {c5}) ∣ p + 1) ∧
    ¬ 313 ∣ p + 1 ∧ ¬ 470461 ∣ p + 1
  obtain ⟨hNext, hG0⟩ := w35_finite_conditions hP hP5 E hN5 hs
    I C D {thr} {c5} hIc hIs hc5 (by norm_num) hC hD
  change ∀ p ∈ P, G0 p at hG0
"""
    for depth in range(1, a["depth"] + 1):
        s += f"""  let G{depth} : ℕ → Prop := fun p => G0 p ∧ ∀ c ∈ C, c ∣ p + 1 → G{depth-1} c
  have hG{depth} : ∀ p ∈ P, G{depth} p := w35_lift_finite_conditions hNext hG0 hG{depth-1}
"""
    return s


def dsimp_pred(n):
    depth = CERT[n["index"]]["depth"]
    return ", ".join([f"G{i}" for i in range(depth, -1, -1)] + ["I", "C", "D"])


def branch(n):
    b, i, exc, inc = n["branch_prime"], n["index"], n["exclude_child"], n["include_child"]
    depth = CERT[i]["depth"]
    child = TREE[inc]
    s = conditions(n)
    s += f"""  have hfinite : ∀ p : Fin {b}, G{depth} (p : ℕ) → (p : ℕ) ∈ I := by
    dsimp only [{dsimp_pred(n)}]
    decide +kernel
  have hJ : ∀ p ∈ P, p < {b} → p ∈ I := fun p hp hlt =>
    hfinite ⟨p, hlt⟩ (hG{depth} p hp)
  by_cases hc : {b} ∈ P
  · exact w35_q7841_node_{inc} hP hP5 E hN5 h32 hs
      (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with {ors(len(child['I']))} <;>
          first | exact hc | (apply hIP; simp))
      (by
        intro p hp hlt
        by_cases h : p < {b}
        · have hh := hJ p hp h
          simp only [I, Finset.mem_insert, Finset.mem_singleton] at hh ⊢
          omega
        · have he : p = {b} := by omega
          subst he
          simp)
  · exact w35_q7841_node_{exc} hP hP5 E hN5 h32 hs hIP
      (by
        intro p hp hlt
        by_cases h : p < {b}
        · exact hJ p hp h
        · have he : p = {b} := by omega
          subst he
          exact absurd hp hc)
"""
    return s


def lower(n):
    return f"""  have h := w35_weighted_abund hP (by norm_num) E
    (A := ({fs(n['I'])} : Finset ℕ)) (fun p hp => hIP p hp)
  norm_num [Finset.prod_insert, Finset.prod_singleton] at h
"""


def upper(n):
    a, I, beta = CERT[n["index"]], n["I"], {int(p): F(v) for p, v in n["beta"].items()}
    depth = a["depth"]
    ifexpr = " ".join(f"if p = {p} then {rat(beta[p])} else" for p in I)
    default = "((p : ℚ) + 1) / ((p : ℚ) - 1)"
    s = conditions(n)
    s += f"""  obtain ⟨S1, _, S3, S4, _, S6, _, S8⟩ := facts hP (hK5 4) E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      {ifexpr}
      {default} := ⟨_, fun _ => rfl⟩
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧
      β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hpI : p ∈ I
    · simp only [I, Finset.mem_insert, Finset.mem_singleton] at hpI
      rcases hpI with {ors(len(I))} <;> rw [hβ] <;> norm_num
    · simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hpI
      obtain ⟨{', '.join('n'+str(j) for j in range(len(I)))}⟩ := hpI
      rw [hβ]
      simp only [{', '.join('n'+str(j) for j in range(len(I)))}, if_false]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({{5}} : Finset ℕ) →
        c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    by_cases hcI : c ∈ I
    swap
    · exfalso
      apply hne
      simp only [I, Finset.mem_insert, Finset.mem_singleton, not_or] at hcI
      obtain ⟨{', '.join('n'+str(j) for j in range(len(I)))}⟩ := hcI
      rw [hβ]
      simp only [{', '.join('n'+str(j) for j in range(len(I)))}, if_false]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hcI
    rcases hcI with {ors(len(I))}
"""
    for c in I:
        w = n["beta_proof"][str(c)]
        if beta[c] == F(c+1, c-1):
            body = """exfalso
apply hne
rw [hβ]
norm_num"""
        elif w["kind"] == "root":
            if c == 313:
                body = "exact absurd hd (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp)"
            else:
                body = "exact absurd hd (S4 470461 (by norm_num) (by norm_num) (by decide) hs p hp)"
        elif w["kind"] in ("known_parent", "nonminimum"):
            par = w["parent"]
            body = f"""obtain rfl : p = {par} := S3 {c} (by norm_num) (by norm_num) (by decide)
  p hp {par} (hIP {par} (by simp)) hd (by norm_num)
"""
            if w["kind"] == "nonminimum":
                smaller = w["smaller_child"]
                body += f"""have hbad := hmin {smaller} (by norm_num) (by norm_num) (by decide) (by norm_num)
omega"""
            else:
                body += "simp only [hβ]\nnorm_num"
        else:
            t, K = w["minimum"], w["minimum"]//c + 1
            body = f"""have hfinite : ∀ k : Fin {K}, G{depth} ({c} * (k : ℕ) - 1) →
    (∀ z ∈ C, z ∣ ({c} * (k : ℕ) - 1) + 1 → {c} ≤ z) →
    {t} ≤ {c} * (k : ℕ) - 1 := by
  dsimp only [{dsimp_pred(n)}]
  decide +kernel
have hpge : {t} ≤ p := by
  by_contra hlt
  obtain ⟨k, hk⟩ := hd
  have hpEq : p = {c} * k - 1 := by omega
  have hklt : k < {K} := by omega
  have harg : G{depth} ({c} * k - 1) := by simpa only [← hpEq] using hG{depth} p hp
  have hmin' : ∀ z ∈ C, z ∣ ({c} * k - 1) + 1 → {c} ≤ z := by
    intro z hz hzdiv
    obtain ⟨hzp, hz2, hz5⟩ := hC z hz
    apply hmin z hzp hz2 (by simpa only [Finset.mem_singleton] using hz5)
    simpa only [← hpEq] using hzdiv
  have hbound := hfinite ⟨k, hklt⟩ harg hmin'
  omega
refine step_ge (by norm_num) hpge (hB p hp).2 ?_
rw [hβ]
norm_num"""
        lines = body.splitlines()
        s += "    · " + lines[0] + "\n" + "\n".join("      " + line for line in lines[1:]) + ("\n" if len(lines)>1 else "")
    IL, Ms = fs(n["IL"]), fs(n["Ms"])
    s += f"""  have hIL : ∀ q ∈ I, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5) →
      q ∈ ({IL} : Finset ℕ) := by
    intro q hq hl
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with {ors(len(I))}
"""
    for p in I:
        if p in n["IL"]:
            s += "    · simp\n"
        else:
            c = min(d.odd_children(p))
            s += f"    · exact absurd (hl {c} (by norm_num) (by norm_num) (by norm_num)) (by norm_num)\n"
    s += f"""  have hX := w35_master5_even hP hP5 E hN5 β hB h4 {n['threshold']}
    I ({IL} : Finset ℕ) ({Ms} : Finset ℕ) hIc hIs hIL
    (by dsimp only [I]; decide +kernel)
    (by
      intro q hq h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl | rfl <;>
        first | omega | (exfalso; apply h2; simp [I]; done) | simp)
    (by decide +kernel) {a['c5']} hc5 {n['zm']} (by norm_num)
    (by
      intro q hq h1 h2 hl h5
      rcases zleaf_cases hq hl h5 with rfl | rfl | rfl | rfl | h <;>
        first | omega | (exfalso; apply h2; simp [I]; done))
  exact w35_fin32 h32 hX (by norm_num [hβ, Finset.prod_insert, Finset.prod_singleton])
"""
    return s


CORE = """set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem w35_q7841_core {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7841) + 1 ∣ 2 ^ m + 1) :
    470461 ∣ 2 ^ m + 1 ∧
      ∀ p ∈ ({3, 23, 79, 157, 313, 919, 7351, 235231, 470461} : Finset ℕ), p ∈ P := by
  obtain ⟨S1, S2, _, _, _, _, S7, _⟩ := facts hP (hK5 4) E
  have hs : 470461 ∣ 2 ^ m + 1 :=
    (show 470461 ∣ 2 ^ (2 * 7841) + 1 from by decide +kernel).trans hd
  have g470461 := S2 470461 (by norm_num) (by norm_num) (by decide) hs
  have g235231 := S1 235231 (by norm_num) (by norm_num) (by decide) 470461 g470461 (by norm_num)
  have g7351 := S1 7351 (by norm_num) (by norm_num) (by decide) 235231 g235231 (by norm_num)
  have g919 := S1 919 (by norm_num) (by norm_num) (by decide) 7351 g7351 (by norm_num)
  have g23 := S1 23 (by norm_num) (by norm_num) (by decide) 919 g919 (by norm_num)
  have g3 := S1 3 (by norm_num) (by norm_num) (by decide) 23 g23 (by norm_num)
  have g313 := S7 313 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have g157 := S1 157 (by norm_num) (by norm_num) (by decide) 313 g313 (by norm_num)
  have g79 := S1 79 (by norm_num) (by norm_num) (by decide) 157 g157 (by norm_num)
  refine ⟨hs, ?_⟩
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem w35_k_q7841 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hd : 2 ^ (2 * 7841) + 1 ∣ 2 ^ m + 1) : False := by
  obtain ⟨hN5, h32⟩ := w35_q7841_five_and_lower hd
  obtain ⟨hs, hIP⟩ := w35_q7841_core hP E hd
  apply w35_q7841_node_0 hP hP5 E hN5 h32 hs hIP
  intro p hp hlt
  have hge : 2 ≤ p := (hP p hp).1.two_le
  have hne : p ≠ 2 := (hP p hp).2
  omega

theorem not_dvd_7841 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) (h4 : padicValNat 2 n % 4 = 2) :
    ¬ 7841 ∣ padicValNat 2 n := by
  intro hd
  obtain ⟨hP, hP5, E⟩ := setup h hS
  rw [he] at E
  have hp : 2 ^ (2 * 7841) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    tpd (mod_of_dvd_two_mod_four hd (by norm_num) h4)
  exact w35_k_q7841 hP hP5 E hp
"""


def body_from(path):
    text = path.read_text()
    begin = text.index("namespace OMA.W35") + len("namespace OMA.W35")
    end = text.rindex("end OMA.W35")
    return text[begin:end].strip() + "\n"


def main():
    fragments = []
    for n in reversed(TREE):
        if n["status"] == "branch":
            proof = branch(n)
        elif n["status"] == "upper_contradiction":
            proof = upper(n)
        elif n["status"] == "lower_contradiction":
            proof = lower(n)
        else:
            raise ValueError(n["status"])
        fragments.append(header(n) + proof)
    fragment = "\n".join(fragments) + "\n" + CORE
    (BASE / "Tree7841.fragment.lean").write_text(fragment)
    result = """import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Exact finite successor and abundance certificate for q=7841.

Generated from tree-budget-k256.json and finite-certificates.json.
The generator is untrusted: all arithmetic assertions below are checked
by the Lean kernel, and all inequalities use the exact balance equation.
-/

namespace OMA.W35

"""
    result += body_from(BASE / "Chain7841Bounds.lean") + "\n"
    result += body_from(BASE / "Chain7841Conditions.lean") + "\n"
    result += fragment + "\nend OMA.W35\n"
    output = BASE / "Chain7841.lean"
    output.write_text(result)
    print(json.dumps({"path": str(output), "bytes": len(result.encode()),
                      "sha256": hashlib.sha256(result.encode()).hexdigest(),
                      "theorem_count": result.count("\ntheorem "),
                      "compiled": False}))


if __name__ == "__main__":
    main()
