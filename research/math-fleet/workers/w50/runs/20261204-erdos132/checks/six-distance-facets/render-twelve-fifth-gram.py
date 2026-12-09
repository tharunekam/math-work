"""Write the original ReflectedGramCore declarations for the ten nine-site residuals."""
from pathlib import Path
import json,sys

packet=Path(__file__).resolve().parent
out=Path(sys.argv[1])
out.mkdir(parents=True,exist_ok=True)
certs=json.loads((packet/"uncapped-twelve-fifth-observer.json").read_text())["certificates"]
assert {(v["root"],v["join"]) for v in certs}=={(r,h) for r in [6,11] for h in range(5)}
for v in certs:
    r,h=v["root"],v["join"]
    name=f"TwelveFifthGramR{r:02}J{h}"
    weights=",\n    ".join(f"({p},[(1,{w})])" for p,w in v["terms"])
    src=f"""import ReflectedGramCore
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Erdos132.UncappedTwelve.C{r}
open Erdos132.ReflectedPattern
def cert{h} : Certificate := ⟨{v['packedWord']},{v['scale']},[(0,0),(0,0),(0,0)],
   [{weights}]⟩
theorem clean{h} : checked 9 5 cert{h}=true := by decide
end Erdos132.UncappedTwelve.C{r}
#print axioms Erdos132.UncappedTwelve.C{r}.clean{h}
"""
    (out/(name+".lean")).write_text(src,encoding="utf8")
print(len(certs))
