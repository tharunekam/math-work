"""Check the full bilateral upper bound and its twenty equality cases."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil

HERE = Path(__file__).resolve().parent
FORBIDDEN = re.compile(rb"\b(?:sorry|admit|sorryAx|native_decide|implemented_by)\b|^\s*axiom\s", re.M)

def verify(stock, build, output, records, compiler, archive_hash):
    start = len(records)
    modules = ["Bilateral", "BilateralWords", *(f"BilateralPage{i:02}" for i in range(12)), "BilateralResults"]
    for name in modules:
        source = HERE / (name + ".lean")
        assert not FORBIDDEN.search(source.read_bytes()), source
        shutil.copyfile(source, build / source.name)
        stock.kernel(build, name)
    ns = "Erdos142Interval90.Bilateral."
    exports = [("BilateralWords",ns+"distinct_twenty"),("BilateralWords",ns+"realizes")]
    exports += [("BilateralResults",ns+name) for name in ("classified","sharp_bound","attaining_boards")]
    axioms = stock.audit(build, "AuditBilateral", exports)
    report = {"source_commit":os.environ["GITHUB_SHA"], "run":os.environ["GITHUB_RUN_ID"],
              "compiler":compiler, "original_archive_sha256":archive_hash, "nodes":8074,
              "ordered_seeds":144, "sharp_upper":38, "attainers":20,
              "tree_sha256":sha256((HERE/"pairs.json").read_bytes()).hexdigest(),
              "commands":records[start:], "axioms":axioms, "exit_status":0}
    (output/"bilateral-verified.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
