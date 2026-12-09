#!/usr/bin/env python3
"""Split the generated certificate at complete group boundaries for independent Lean checks."""
import argparse
from pathlib import Path
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
text = args.source.read_text()
end = "end Erdos1052.Catalogue53791.Primality"
prefix, groups = text.split("private def targets0 :", 1)
groups, final = ("private def targets0 :" + groups).split("theorem candidates_checked", 1)
bodies = re.split(r"(?=private def targets[0-9]+ :)", groups)[1:]
assert bodies and all(body.startswith(f"private def targets{i} :") for i,body in enumerate(bodies))
target = args.output
target.mkdir(parents=True, exist_ok=True)
(target/"Catalogue53791PrattTools.lean").write_text(prefix.replace("private theorem ", "theorem ") + end + "\n")
head = "namespace Erdos1052.Catalogue53791.Primality\nopen Repeated41TailPratt\nset_option maxRecDepth 32768\nset_option maxHeartbeats 0\n\n"
modules = []
for i, body in enumerate(bodies):
    m = f"Catalogue53791PrattGroup{i}"
    modules.append(m)
    (target/(m+".lean")).write_text("import Catalogue53791PrattTools\n\n" + head +
        body.replace("private def targets", "def targets").replace("private theorem checked", "theorem checked") + end + "\n")
(target/"Catalogue53791Pratt.lean").write_text("".join("import "+m+"\n" for m in modules) +
    "\n"+head+"theorem candidates_checked"+final)
