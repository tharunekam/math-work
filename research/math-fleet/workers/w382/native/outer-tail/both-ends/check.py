"""Build the 144 certified end cases and audit the exact cardinality and equality theorems."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
sys.path.insert(0,str(HERE.parents[1] / "forty-with-fourteen-even" / "seed7576119"))
from project import VERSION, prepare
from pages import make_pages, NS

worker, prior, exe, build, output = [Path(a).resolve() for a in sys.argv[1:]]
stock, artifact, original_hash, records = prepare(worker, prior, exe, build, output, foundations=())
modules = make_pages(build)
sources = [(HERE.parent / "lean", "OuterTail14"), (HERE, "OuterPacking"), (HERE, "OuterEndTree"), (HERE, "OuterEndWords")]
for directory, name in sources:
    shutil.copyfile(directory/(name+".lean"), build/(name+".lean"))
    stock.kernel(build,name)
for module in modules:
    stock.kernel(build,module)
shutil.copyfile(HERE/"OuterEndResults.lean", build/"OuterEndResults.lean")
stock.kernel(build,"OuterEndResults")
exports = [("OuterEndWords",NS+"."+n) for n in ("realizes","distinct_fifty_four")]
exports += [("OuterEndResults",NS+"."+n) for n in ("classified","sharp_bound","attaining_boards")]
axioms=stock.audit(build,"AuditOuterEnd",exports)
receipt={"compiler":VERSION,"commit":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],
         "original_artifact":artifact["id"],"original_sha256":original_hash,
         "base64_file_sha256":sha256((HERE/"certificate.b64").read_bytes()).hexdigest(),
         "roots":144,"tree_nodes":31824,"equality_boards":54,"commands":records,"axioms":axioms,"exit_status":0}
(output/"verified.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
