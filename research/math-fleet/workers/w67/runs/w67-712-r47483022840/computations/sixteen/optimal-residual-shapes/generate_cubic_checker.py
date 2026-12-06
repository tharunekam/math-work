"""Emit explicit integer coefficient maps for the seven fixed cone substitutions."""

from itertools import combinations_with_replacement
import json
from pathlib import Path
from two_weight_residual import transforms, TRANSFORMS


ROOT = Path(__file__).resolve().parent
terms = list(combinations_with_replacement(range(3), 3))
names = ["c"+"".join(map(str,t)) for t in terms]
start_points = ((1,0,0),(0,1,0),(0,2,13),(0,0,1),(2,0,13))
starts = ((0,1,2),(2,0,4),(2,4,3))
pullbacks = list(zip(["midA","midB","midC","midCentre"], TRANSFORMS,
    [("(2*x+y+z)","y","z"),("x","(x+2*y+z)","z"),("z","y","(x+y+2*z)"),
     ("(x+z)","(x+y)","(y+z)")]))
# The third triangle has generators (e0+e2), (e1+e2), (2e2).
pullbacks[2] = ("midC",TRANSFORMS[2],("x","y","(x+y+2*z)"))
pullbacks += list(zip(["initialA","initialB","initialC"],transforms(start_points,starts),
    [("x","(y+2*z)","(13*z)"),("(y+2*z)","(2*x)","(13*x+13*z)"),
     ("(2*y)","(2*x)","(13*x+13*y+z)")]))


def lean_source():
    s = """import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FleetHelpers.TernaryCubicCertificate

structure Form where
"""
    s += "".join("  "+name+" : ℤ\n" for name in names)
    s += "\ndef value (f : Form) (x y z : ℝ) : ℝ :=\n  "
    def monomial(t):
        factors = [str(len(set(__import__("itertools").permutations(t))))]
        factors += ["(f."+names[terms.index(t)]+" : ℝ)"]
        factors += ["xyz"[a] for a in t]
        return "*".join(factors)
    s += " +\n  ".join(monomial(t) for t in terms)+"\n\n"
    s += "def Nonnegative (f : Form) : Prop := ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ value f x y z\n\n"
    s += "def positiveCoefficients (f : Form) : Bool := decide (\n  " + " ∧ ".join("0 ≤ f."+a for a in names)+")\n\n"
    s += "private theorem coefficients_sound (f : Form) (yes : positiveCoefficients f = true) : Nonnegative f := by\n"
    s += "  unfold positiveCoefficients at yes\n  have h := of_decide_eq_true yes\n  obtain ⟨"+",".join("h"+str(i) for i in range(10))+"⟩ := h\n"
    for i,name in enumerate(names):
        s+=f"  have r{i} : (0 : ℝ) ≤ f.{name} := by exact_mod_cast h{i}\n"
    s += "  intro x y z hx hy hz\n  unfold value\n  positivity\n\n"
    for name,M,args in pullbacks:
        items = []
        for row in M:
            items.append("+".join((str(c)+"*" if c!=1 else "")+"f."+names[i] for i,c in row))
        s += f"def {name} (f : Form) : Form :=\n  ⟨"+",\n   ".join(items)+"⟩\n\n"
        s += f"private theorem {name}_value (f : Form) (x y z : ℝ) :\n"
        s += f"    value ({name} f) x y z = value f {' '.join(args)} := by\n  unfold value {name}\n  push_cast\n  ring\n\n"
    s += """
private theorem mid_cover (f : Form) (ha : Nonnegative (midA f)) (hb : Nonnegative (midB f))
    (hc : Nonnegative (midC f)) (hm : Nonnegative (midCentre f)) : Nonnegative f := by
  intro x y z hx hy hz
  by_cases a : y+z ≤ x
  · have h := ha ((x-y-z)/2) y z (by linarith only [a]) hy hz
    rwa [midA_value,show 2*((x-y-z)/2)+y+z=x by ring] at h
  by_cases b : x+z ≤ y
  · have h := hb x ((y-x-z)/2) z hx (by linarith only [b]) hz
    rwa [midB_value,show x+2*((y-x-z)/2)+z=y by ring] at h
  by_cases c : x+y ≤ z
  · have h := hc x y ((z-x-y)/2) hx hy (by linarith only [c])
    rwa [midC_value,show x+y+2*((z-x-y)/2)=z by ring] at h
  have h := hm ((x+y-z)/2) ((y+z-x)/2) ((x+z-y)/2)
    (by linarith only [c]) (by linarith only [a]) (by linarith only [b])
  rwa [midCentre_value,show (x+y-z)/2+(x+z-y)/2=x by ring,
    show (x+y-z)/2+(y+z-x)/2=y by ring,show (y+z-x)/2+(x+z-y)/2=z by ring] at h

private theorem initial_cover (f : Form) (ha : Nonnegative (initialA f))
    (hb : Nonnegative (initialB f)) (hc : Nonnegative (initialC f)) : Nonnegative f := by
  intro x y z hx hy hz
  by_cases a : 2*z ≤ 13*y
  · have h := ha x (y-2*z/13) (z/13) hx (by linarith only [a]) (by positivity)
    rwa [initialA_value,show y-2*z/13+2*(z/13)=y by ring,show 13*(z/13)=z by ring] at h
  by_cases b : 2*z ≤ 13*(x+y)
  · have h := hb (y/2) (x-2*(z/13-y/2)) (z/13-y/2)
      (by positivity) (by linarith only [b]) (by linarith only [a])
    rwa [initialB_value,show x-2*(z/13-y/2)+2*(z/13-y/2)=x by ring,
      show 2*(y/2)=y by ring,show 13*(y/2)+13*(z/13-y/2)=z by ring] at h
  have h := hc (y/2) (x/2) (z-13*(y/2)-13*(x/2))
    (by positivity) (by positivity) (by linarith only [b])
  rwa [initialC_value,show 2*(x/2)=x by ring,show 2*(y/2)=y by ring,
    show 13*(y/2)+13*(x/2)+(z-13*(y/2)-13*(x/2))=z by ring] at h

def check : ℕ → Form → Bool
  | 0,f => positiveCoefficients f
  | n+1,f => positiveCoefficients f || (check n (midA f) &&
      (check n (midB f) && (check n (midC f) && check n (midCentre f))))

theorem check_sound (n : ℕ) (f : Form) (yes : check n f = true) : Nonnegative f := by
  induction n generalizing f with
  | zero => exact coefficients_sound f yes
  | succ n ih =>
    simp only [check,Bool.or_eq_true_iff,Bool.and_eq_true_iff] at yes
    rcases yes with h | ⟨a,b,c,e⟩
    · exact coefficients_sound f h
    · exact mid_cover f (ih _ a) (ih _ b) (ih _ c) (ih _ e)

def certified (n : ℕ) (f : Form) :=
  check n (initialA f) && (check n (initialB f) && check n (initialC f))

theorem certified_sound (n : ℕ) (f : Form) (yes : certified n f = true) : Nonnegative f := by
  simp only [certified,Bool.and_eq_true_iff] at yes
  exact initial_cover f (check_sound _ _ yes.1) (check_sound _ _ yes.2.1) (check_sound _ _ yes.2.2)

end FleetHelpers.TernaryCubicCertificate
"""
    return s


if __name__=="__main__":
    (ROOT/"TernaryCubicCertificate.lean").write_text(lean_source())
    receipt=json.loads((ROOT/"two-weight-273-76.json").read_text())
    records=receipt["records"]
    s="""import FleetHelpers.TernaryCubicCertificate

namespace FleetHelpers.TwoWeight273
open FleetHelpers.TernaryCubicCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""
    pages=[]
    for number,offset in enumerate(range(0,len(records),8)):
        name="page"+str(number)
        pages.append(name)
        tuples=["⟨"+",".join(map(str,record["tensor"]))+"⟩" for record in records[offset:offset+8]]
        s+="\ndef "+name+" : List Form := [\n  "+",\n  ".join(tuples)+"]\n"
        s+=f"theorem {name}_checked : {name}.all (certified 3) = true := by decide +kernel\n"
    s+="\ndef corpus : List Form := "+(" ++ ".join(pages))+"\n"
    s+="\ntheorem corpus_checked : corpus.all (certified 3) = true := by\n"
    s+="  simp [corpus,List.all_append,"+",".join(x+"_checked" for x in pages)+"]\n"
    s+="\ntheorem corpus_nonnegative {f : Form} (hf : f ∈ corpus) : Nonnegative f :=\n"
    s+="  certified_sound 3 f (List.all_eq_true.mp corpus_checked f hf)\n\nend FleetHelpers.TwoWeight273\n"
    (ROOT/"TwoWeight273.lean").write_text(s)
