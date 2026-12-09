"""Extract the byte-identical source declarations and append the independent finite proof."""
from hashlib import sha256
from pathlib import Path
import json
import sys
here = Path(__file__).resolve().parent
source = Path(sys.argv[1]) if len(sys.argv) > 1 else next((here.parents[1]/"e107-fixed/reduced-candidate/proofs").glob("*.lean"))
data = source.read_bytes()
digest = sha256(data).hexdigest()
assert digest == "53e0f187ea17db7a6b65ea38e2ed19b54c9a15e13215ab4a6908ee603530a703"
lines = data.decode().splitlines(keepends=True)
spans = []
def span(a,b):
    text="".join(lines[a-1:b])
    spans.append({"first":a,"last":b,"sha256":sha256(text.encode()).hexdigest()})
    return text
parts = ["import Init\n\n", span(7,16), span(36,53), span(181,202),
         "\nend OMA.E107ReachBridge\n\nnamespace OMA.E107ReachCNF\nopen OMA.E107ReachBridge\n",
         span(454,461),span(706,724),span(779,816),
         "\nend OMA.E107ReachCNF\n\nnamespace OMA.E107TraceSolver\n", span(2200,2200),
         "\nend OMA.E107TraceSolver\n\nnamespace OMA.E107CompactProof\nopen OMA.E107ReachBridge OMA.E107TraceSolver\n",
         span(2275,2293),
         span(2328,2328),span(2332,2347),span(2349,2353),span(2427,2427),
         "\nend OMA.E107CompactProof\n\n", (here/"Proof.lean.inc").read_text()]
(here/"E107CaseZero.lean").write_text("".join(parts))
(here/"source-spans.json").write_text(json.dumps({"candidate_file":source.name,"candidate_sha256":digest,"copied_spans":spans},indent=2)+"\n")
