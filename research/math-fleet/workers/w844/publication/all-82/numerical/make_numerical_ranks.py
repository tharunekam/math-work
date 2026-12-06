"""Build the literal numerical consequences of the canonical 82-rank reductions."""
from pathlib import Path
import hashlib,json
base=Path(__file__).resolve().parent
src=base/"canon-files/reductions"
spec=json.loads((base/"sources.json").read_bytes())
originals=[]
for record in spec["reductions"]:
    data=(src/Path(record["path"]).name).read_bytes()
    h=hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
    assert h==record["blob"]
    originals.append(data.decode())
old0="OMA.R_OeisA247824_conjecture_2_R2"
old1=old0+"_H4_R1"
old2=old1+"_H1_R1"
def renamed(body):
    for a,b in [(old2,"W844Numerical.Smaller"),(old1,"W844Numerical.Windows"),(old0,"W844Numerical.Residual")]:
        body=body.replace(a,b)
    return body
out="module\npublic import Mathlib.NumberTheory.PrimeCounting\n\n@[expose] public section\n"
h4=originals[0].split("def H4 : Prop :=",1)[1].split("\nsection\n",1)[0]
assert h4.count("Nat.primeCounting")==1
out+="namespace W844Numerical.Residual\n\ndef H4 : Prop :="+h4+"\nend W844Numerical.Residual\n"
for body in originals[1:]:
    assert len([l for l in body.splitlines() if l.startswith("import ")])==1
    out+="\n"+renamed(body.split("\n",1)[1])
out+="""
namespace W844Numerical

/-- The literal eight global endpoint counts and all local differences rule out
each of the 82 registered candidate indices. The two lower bounds accept the
weaker inequalities already present in the public Lean files. -/
theorem all_ranks_of_five
    (first : Smaller.H1) (second : Smaller.H2) (third : Smaller.H3)
    (localRanks : Windows.H2)
    (five : Nat.primeCounting 28006150079 = 1217243858 ∧
            Nat.primeCounting 204778727327 = 8190661670 ∧
            Nat.primeCounting 555157672301 = 21351698638 ∧
            Nat.primeCounting 11092009835083 = 382482495196 ∧
            Nat.primeCounting 30110134441897 = 1003670521508) :
    Residual.H4 := by
  apply Windows.main _ localRanks
  apply Smaller.main first second third
  rcases five with ⟨a,b,c,d,e⟩
  unfold Smaller.H4
  exact ⟨by omega, b.ge, by omega, ⟨by omega, d.le⟩, e.le⟩

end W844Numerical
#print axioms W844Numerical.all_ranks_of_five
"""
(base/"W844NumericalRanks.lean").write_text(out)
