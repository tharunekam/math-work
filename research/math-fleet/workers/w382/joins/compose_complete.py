"""Compose the original complete interval shards with the independently checked geometric extension proof."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
original=Path(sys.argv[1]).resolve()
root=Path(sys.argv[2]).resolve()
resolution=root/"resolution"
assembled=root/"merged"
final=root/"complete"
SOURCE="94590ed649c6422c851c0c0df73d239cf5d10e14"
assert subprocess.check_output(["git","-C",str(original),"rev-parse","HEAD"],text=True).strip()==SOURCE
worker=original/"research/math-fleet/workers/w382"
sys.path.insert(0,str(worker/"segments"))
sys.path.insert(0,str(worker/"search"))
spec=importlib.util.spec_from_file_location("exact_original_composer",worker/"segments"/"hosted.py")
checked=importlib.util.module_from_spec(spec)
spec.loader.exec_module(checked)
manifest=json.loads((resolution/"manifest.json").read_bytes())
plan=json.loads((resolution/"preflight.json").read_bytes())
assert manifest["worker"]==plan["worker"]==SOURCE
assert plan["lanes"]==28 and manifest["operations"]==5525286
names=manifest["vectors"]+[manifest["table"],manifest["wires"]]+[
    q["module"] for q in manifest["inputs"]+manifest["steps"]]
assert len(set(names))==manifest["generated"]["generated_files"]
fingerprints={name:hashlib.sha256((resolution/(name+".lean")).read_bytes()).hexdigest() for name in names}
assert checked.digest(fingerprints)==manifest["generated"]["all_sources_sha256"]
for name in names:
    assert (resolution/(name+".olean")).is_file()
    assert not re.search(r"(?m)\b(?:error|warning):",(resolution/(name+".log")).read_text())
version=subprocess.check_output(["lean","+"+checked.PIN,"--version"],text=True).strip()
assert checked.COMPILER in version
checked.join(resolution,manifest,version)
proof=json.loads((resolution/"checker-result.json").read_bytes())
assert proof["exit_status"]==0 and proof["worker"]==SOURCE
adjacent=json.loads((assembled/"conditional44.receipt.json").read_bytes())
assert adjacent["exit_status"]==0 and adjacent["adjacent_ordinary_kernel"]==47539218474
final.mkdir(exist_ok=True)
for directory in (resolution,assembled):
    for file in sorted(directory.glob("*.olean")):
        lean=file.with_suffix(".lean")
        assert lean.is_file()
        output=final/file.name
        if output.exists():
            assert (final/lean.name).read_bytes()==lean.read_bytes(),lean.name
        else:
            shutil.copyfile(file,output)
            shutil.copyfile(lean,final/lean.name)
ns = "Erdos142Interval90.CertifiedContiguous."
shutil.copyfile(HERE / "Combined44.lean", final / "Combined44.lean")
checked.kernel(final, "Combined44")
exports = [("Combined44", ns + n) for n in ("exact_density", "upper44")]
upper = checked.audit(final, "AuditUnconditional44", exports)
upper_record = {"worker": os.environ["GITHUB_SHA"], "compiler": version, "unconditional_upper": 44,
                "resolution_worker": SOURCE, "resolution_operations": manifest["operations"],
                "axioms": upper, "exit_status": 0}
(final / "unconditional44.receipt.json").write_text(json.dumps(upper_record, indent=2) + "\n")
print(json.dumps(upper_record), flush=True)

# The count-addition lemma used in RemainingCases lives in the original
# WindowBound90 module. Earlier interval archives need not include that module.
prior = Path(os.environ["PRIOR"]).resolve()
def restore_original(name):
    if name == "Std":
        return
    relative, expected = checked.BASE[name]
    data = (prior / relative).read_bytes()
    assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == expected, name
    source = final / (name + ".lean")
    if source.exists():
        assert source.read_bytes() == data, name
        if (final / (name + ".olean")).is_file():
            return
    source.write_bytes(data)
    for dependency in checked.imports(source):
        restore_original(dependency)
    checked.kernel(final, name)

restore_original("WindowBound90")
shutil.copyfile(HERE / "RemainingCases.lean", final / "RemainingCases.lean")
checked.kernel(final, "RemainingCases")
exports += [("RemainingCases", ns+n) for n in ("backwards_free","backwards_count","upper40_of_two","upper40_iff_two")]
axioms=checked.audit(final,"AuditDenseReduction",exports)
receipt=dict(worker=os.environ["GITHUB_SHA"],compiler=version,original_resolution=SOURCE,
             original_extension=adjacent["extensions_source"],original_prefixes=adjacent["adjacent_source"],
             resolution_operations=5525286,verified_prefixes=2892,unconditional_upper=44,
             exact_remaining_half_populations=[21,22],axioms=axioms,exit_status=0)
(final/"complete44.receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt,indent=2),flush=True)
