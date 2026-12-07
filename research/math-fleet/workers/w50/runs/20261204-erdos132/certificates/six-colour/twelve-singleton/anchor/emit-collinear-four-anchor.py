"""Generate the 625 exact four-hue classification branches for the collinear 012323 anchor."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

out=Path(sys.argv[1])
out.mkdir(parents=True,exist_ok=True)
pre="Erdos132.TwelveSingleton.CollinearFourAnchor"
base="""import Mathlib

namespace Erdos132.TwelveSingleton.CollinearFourAnchor

def value (q : ℝ) : Fin 5 → ℝ := ![1,4,9,16,q]

def admissible (q : ℝ) := 0<q ∧ q≠1 ∧ q≠4 ∧ q≠9 ∧ q≠16

def possible (q X H : ℝ) : Prop :=
  (X=4 ∧ H=0) ∨ (q=25 ∧ (X = -4 ∨ X=20) ∧ H=0) ∨
  (q=36 ∧ X=24 ∧ H=0) ∨ (q=6 ∧ X=14 ∧ H=60)

def firstEquation (q : ℝ) (a b d : Fin 5) :=
  2*value q d + value q a - 3*value q b - 6
def secondEquation (q : ℝ) (a b e : Fin 5) :=
  value q e + value q a - 2*value q b - 8
def abscissa (q : ℝ) (a b : Fin 5) := value q a - value q b + 4
def height (q : ℝ) (a b : Fin 5) := 16*value q a - (abscissa q a b)^2

end Erdos132.TwelveSingleton.CollinearFourAnchor
"""
(out/"CollinearFourAnchorBase.lean").write_text(base)
reals=["(1 : ℝ)","(4 : ℝ)","(9 : ℝ)","(16 : ℝ)","q"]
coeff=[(1,0),(4,0),(9,0),(16,0),(0,1)]
def number(x):
    x=Fraction(x)
    return f"({x.numerator} / {x.denominator} : ℝ)" if x.denominator!=1 else f"({x.numerator} : ℝ)"
def linear(terms):
    return tuple(sum(k*v[i] for k,v in terms) for i in range(2))
pages=[]
count=[0,0,0]
for a,b in product(range(5),repeat=2):
    mod=f"CollinearFourAnchor{a}{b}"
    lines=["import CollinearFourAnchorBase","",f"namespace {pre}","","set_option maxHeartbeats 0",""]
    for d,e in product(range(5),repeat=2):
        F=linear([(2,coeff[d]),(1,coeff[a]),(-3,coeff[b]),(-1,(6,0))])
        G=linear([(1,coeff[e]),(1,coeff[a]),(-2,coeff[b]),(-1,(8,0))])
        X=f"({reals[a]}-{reals[b]}+4)"
        height=f"(16*{reals[a]}-{X}^2)"
        lines.extend([f"private theorem p{a}{b}{d}{e} (q : ℝ) (good : admissible q)",
          f"    (hf : firstEquation q {a} {b} {d}=0) (hg : secondEquation q {a} {b} {e}=0)",
          f"    (nonnegative : 0≤height q {a} {b}) : possible q (abscissa q {a} {b}) (height q {a} {b}) := by",
          f"  change 2*{reals[d]}+{reals[a]}-3*{reals[b]}-6=0 at hf",
          f"  change {reals[e]}+{reals[a]}-2*{reals[b]}-8=0 at hg",
          f"  change 0≤{height} at nonnegative",f"  change possible q {X} {height}"])
        if F[1] or G[1]:
            V,h=(F,"hf") if F[1] else (G,"hg")
            root=Fraction(-V[0],V[1])
            lines.extend(["  obtain ⟨positive,h1,h4,h9,h16⟩ := good",f"  have fixed : q={number(root)} := by",
                         f"    linear_combination {number(Fraction(1,V[1]))} * {h}",
                         "  subst q","  norm_num [possible] at *"])
            count[0]+=1
        elif F[0] or G[0]:
            V,h=(F,"hf") if F[0] else (G,"hg")
            lines.extend(["  have bad : (1 : ℝ)=0 := by",
                          f"    linear_combination {number(Fraction(1,V[0]))} * {h}","  norm_num at bad"])
            count[1]+=1
        else:
            lines.append("  norm_num [possible]")
            count[2]+=1
        lines.append("")
    lines.extend([f"theorem pair{a}{b} (q : ℝ) (good : admissible q) (d e : Fin 5)",
        f"    (hf : firstEquation q {a} {b} d=0) (hg : secondEquation q {a} {b} e=0)",
        f"    (nonnegative : 0≤height q {a} {b}) : possible q (abscissa q {a} {b}) (height q {a} {b}) := by",
        "  fin_cases d <;> fin_cases e"])
    for d,e in product(range(5),repeat=2):
        lines.append(f"  · exact p{a}{b}{d}{e} q good hf hg nonnegative")
    lines.extend(["",f"end {pre}","",f"#print axioms {pre}.pair{a}{b}",""])
    (out/(mod+".lean")).write_text("\n".join(lines))
    pages.append(mod)
assert count==[368,256,1]
file=[f"import {p}" for p in pages]+["",f"namespace {pre}","",
 "theorem signature_cases (q : ℝ) (good : admissible q) (a b d e : Fin 5)",
 "    (hf : firstEquation q a b d=0) (hg : secondEquation q a b e=0)",
 "    (nonnegative : 0≤height q a b) : possible q (abscissa q a b) (height q a b) := by",
 "  fin_cases a <;> fin_cases b"]
for a,b in product(range(5),repeat=2):
    file.append(f"  · exact pair{a}{b} q good d e hf hg nonnegative")
file+=["","theorem coordinate_cases (q x y : ℝ) (good : admissible q) (a b d e : Fin 5)",
 "    (ha : x^2+y^2=value q a) (hb : (x-2)^2+y^2=value q b)",
 "    (hd : (x-3)^2+y^2=value q d) (he : (x-4)^2+y^2=value q e) : possible q (4*x) (16*y^2) := by",
 "  have f : firstEquation q a b d=0 := by unfold firstEquation; rw [←ha,←hb,←hd]; ring",
 "  have g : secondEquation q a b e=0 := by unfold secondEquation; rw [←ha,←hb,←he]; ring",
 "  have X : abscissa q a b=4*x := by unfold abscissa; rw [←ha,←hb]; ring",
 "  have H : height q a b=16*y^2 := by unfold height; rw [X,←ha]; ring",
 "  have nonnegative : 0≤height q a b := by rw [H]; positivity",
 "  simpa only [X,H] using signature_cases q good a b d e f g nonnegative",
 "",f"end {pre}","",f"#print axioms {pre}.signature_cases",f"#print axioms {pre}.coordinate_cases",""]
(out/"CollinearFourAnchor.lean").write_text("\n".join(file))
