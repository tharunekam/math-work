"""Build two timed proofs of the same registered offset, sharing all verified inputs."""
from pathlib import Path
import hashlib
import json

cache = Path(__file__).resolve().parent
out = cache / "cache-comparison"
out.mkdir(exist_ok=True)
baseline = (cache / "registered-shards/Owner36RegisteredBlocks.lean").read_text()
marker = "namespace A325480Modular\n\nopen private checkOwnerSeed ownerSeed ownerRemainder siftMask nextMaskStates stateMask\n  "
start = baseline.index(marker+"candidateMask")
end_marker = "namespace A325480Modular\nopen private checkOwnerSeed ownerSeed ownerRemainder siftMask nextMaskStates stateMask\n  from"
end = baseline.index(end_marker, start + len(marker))
frozen = next((cache / "cached-words/proofs").glob("*.lean")).read_text()
lo = frozen.index(marker+"tablesFor")
hi = frozen.index(end_marker, lo + len(marker))
replacement = frozen[lo:hi]
assert "private def quickChoices" in replacement
assert "private def cofactorWord" in replacement
core = baseline[:start] + replacement + baseline[end:]
changed = out / "Owner36CachedRegisteredBlocks.lean"
changed.write_text(core)
sample = (cache / "Owner36WordsCheckedSample.lean").read_text()
numeral = sample.split("theorem checkedWordOffset :")[1].split("(c := ")[1].split(")")[0]
proofs = [changed]
for base, label in [("Owner36RegisteredBlocks","Plain"),("Owner36CachedRegisteredBlocks","Cached")]:
    file = out / f"Owner36Trial{label}.lean"
    file.write_text(f"""import {base}
namespace A325480Modular.AnchorCertificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem registeredTrial{label} : Covered 25 0 1 :=
  block_of (code := {numeral}) (by decide +kernel)

#print axioms registeredTrial{label}
end A325480Modular.AnchorCertificate
""")
    proofs.append(file)
info = {"target":"A325480, width 36, seed 25, first offset","nodes":34,
        "numeral":numeral,"source":{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in proofs}}
(out/"manifest.json").write_text(json.dumps(info,indent=2)+"\n")
print(info)
