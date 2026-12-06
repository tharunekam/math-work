"""Combine the eleven early/obstruction banks with two independent ordered-extension archives."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from bind_two_ordered_archives import stage
from check_compiled_sources import compile_files

W50 = "6e8fa2541f4853486857130c5bc82f5bd4694909"
PREFIX = Path("research/math-fleet/workers/w50/runs/20261204-erdos132/certificates")
NAMES = {"w50-early-six-objects", "six-index-deps", "six-index-final"} | {
    "six-index-shard-" + str(i) for i in range(8)}
ENDPOINT = "OrderedNineTenComplete"
ENDPOINT_SHA = "69fc8196c14d3d28a5866852dd1327da9d01686b9f818e586475a6701d665b36"


def sha(path):
    import hashlib
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def main():
    workspace = Path(os.environ["GITHUB_WORKSPACE"])
    work = Path(os.environ["RUNNER_TEMP"])/"ordered-nine-ten"
    work.mkdir()
    root = workspace/"evidence"
    if subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip() != W50:
        raise ValueError("wrong geometric source revision")
    canonical = root/PREFIX
    driver = Path(__file__).resolve().parent
    sys.path.insert(0, str(canonical))
    from assemble_nine_ten import restore
    spec = json.loads((canonical/"nine-ten-checked-release.json").read_bytes())
    banks = {entry["name"]: entry for entry in spec["artifacts"] if entry["name"] in NAMES}
    if set(banks) != NAMES or len(banks) != 11:
        raise ValueError("the eleven early and obstruction providers must all be present")
    with TemporaryDirectory(dir=work) as temp:
        physical = [restore(banks[name], work/name, Path(temp)) for name in sorted(banks)]
    stored = {}
    for folder in physical:
        for src in folder.rglob("*.lean"):
            name = src.relative_to(folder).as_posix()
            digest = sha(src)
            if stored.get(name,digest) != digest:
                raise ValueError("overlapping early/obstruction source conflict: " + name)
            stored[name] = digest
    patterns = json.loads((canonical/"indexed-six-source-hashes.json").read_bytes())
    if (patterns["patterns"] != 4835 or len(patterns["source_sha256"]) != 617 or
        any(stored.get(n) != v for n,v in patterns["source_sha256"].items())):
        raise ValueError("indexed six-site source inventory differs")
    ordered = json.loads((driver/"ordered-geometry-two-archives.json").read_bytes())
    required = ["TenCatalogueConclusion.olean", "NineCatalogueEmbedding.olean", "CoverageCatalogue.olean",
                "CanonicalNineInterface.olean", "CanonicalComplete.olean"]
    packet = work/"ordered"
    packet.mkdir()
    objects, inventory = stage(ordered,packet,required)
    sources = driver/"canonical-geometry"
    targets = ["NineClassifiedDistances", "CanonicalNineVerifiedRanges", "CanonicalNinePhysical", ENDPOINT]
    inputs = dict(ordered["consumer_source_sha256"], **{ENDPOINT+".lean": ENDPOINT_SHA})
    paths = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    output = workspace/"ordered-verdict"
    compile_files(shutil.which("lean"),sources,[objects,*physical,*paths],output,inputs,targets)
    for name in targets:
        shutil.copyfile(sources/(name+".lean"),output/(name+".lean"))
    grade = json.loads((output/(ENDPOINT+".checked.json")).read_bytes())
    for endpoint in ["classify", "nine_and_ten"]:
        if "'Erdos132.OrderedNineTenComplete."+endpoint+"' depends on axioms:" not in grade["stdout"]:
            raise ValueError("missing physical kernel axiom report: "+endpoint)
    report = {"physical_provider_sources": banks, "ordered_producers": ordered,
              "physical_indexed_sources": len(patterns["source_sha256"]), "geometrically_rejected_roots": 4835,
              "ordered_physical_module_count":len(inventory), "source_sha256":inputs,
              "kernel_grade":grade,"exit":0}
    (output/"ordered-unconditional.json").write_text(json.dumps(report,indent=2)+"\n")
    print("Both unconditional geometric endpoints passed using the ordered-extension proof.",flush=True)


if __name__ == "__main__":
    main()
