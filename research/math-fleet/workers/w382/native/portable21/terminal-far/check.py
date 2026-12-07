"""Run the 2,565-context ordinary-kernel endpoint on the original dependency archive."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
sys.path.insert(0,str(HERE.parents[1]/"forty-with-fourteen-even"/"seed7576119"))
from project import VERSION, prepare
from pages import generate, NS

worker,prior,exe,build,output=[Path(a).resolve() for a in sys.argv[1:]]
stock,meta,original_hash,records=prepare(worker,prior,exe,build,output,foundations=())
shutil.copyfile(HERE/"TerminalFar.lean",build/"TerminalFar.lean")
stock.kernel(build,"TerminalFar")
for module in generate(build):
    stock.kernel(build,module)
axioms=stock.audit(build,"AuditTerminalFar",[("TerminalFar",NS+".accepts_sound"),
    ("TerminalFarResults",NS+".all_terminal_cases"),("TerminalFarResults",NS+".terminal_right_upper")])
inputs={n:sha256((HERE/n).read_bytes()).hexdigest() for n in
        ("contexts.tsv","certificate.b64","partitions.json","TerminalFar.lean","pages.py")}
receipt={"commit":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":VERSION,
         "original_artifact":meta["id"],"original_sha256":original_hash,"inputs":inputs,
         "contexts":2565,"nodes":9153,"commands":records,"axioms":axioms,"exit_status":0}
(output/"verified.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
