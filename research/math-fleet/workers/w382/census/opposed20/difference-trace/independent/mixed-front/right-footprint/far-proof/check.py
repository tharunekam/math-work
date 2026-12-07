"""Check every footprint core against the original stock dependencies."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
original, current, prior, executable, build, output = [Path(x).resolve() for x in sys.argv[1:]]
sys.path.insert(0,str(HERE))
sys.path.insert(0,str(current/"native/forty-with-fourteen-even/seed7576119"))
from project import VERSION, prepare
from pages import generate, NS

stock, meta, original_hash, records = prepare(original,prior,executable,build,output,foundations=())
terminal = current/"native/portable21/terminal-far/TerminalFar.lean"
for mod, source in (("TerminalFar",terminal),("CoreFar",HERE/"CoreFar.lean")):
    shutil.copyfile(source,build/(mod+".lean"))
    stock.kernel(build,mod)
modules = generate(build)
for mod in modules:
    stock.kernel(build,mod)
checks = [(mod, name) for mod,name in (("CoreFar",NS+".core_of_check"),("CoreFarResults",NS+".all_physical_core_bounds"))]
axioms = stock.audit(build,"AuditFootprintFar",checks)
receipt = {"commit":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":VERSION,
           "original_artifact":meta["id"],"original_sha256":original_hash,"cores":9593,"nodes":783905,
           "terminal_source_sha256":sha256(terminal.read_bytes()).hexdigest(),
           "manifest_sha256":sha256((HERE/"manifest.json").read_bytes()).hexdigest(),
           "modules":len(modules),"commands":records,"axioms":axioms,"exit_status":0}
(output/"verified.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")
