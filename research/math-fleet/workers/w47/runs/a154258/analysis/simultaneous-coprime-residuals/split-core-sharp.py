"""Keep individual exhaustive finite-range kernel proofs within independent compiler processes."""

import re
import sys
from pathlib import Path


def split(source, output):
    prefix = source.stem
    full = source.read_text()
    head, theorem = full.split("\ntheorem ", 1)
    clauses = ["theorem " + s for s in theorem.split("\ntheorem ")]
    ns = next(s.split("namespace ",1)[1] for s in head.splitlines() if s.startswith("namespace "))
    end = f"\nend {ns}\n"
    shared = prefix + "Data"
    (output / (shared + ".lean")).write_text(head + end)
    order, leaves, merges = [shared], [], []
    for clause in clauses:
        if "checkedRange_of_all" not in clause:
            merges.append(clause)
            continue
        name = re.match(r"theorem (v[0-9]+_[0-9]+)", clause).group(1)
        unit = prefix + "Case" + name[1:].replace("_","To")
        header = f"""module

prelude
public import {shared}
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
namespace {ns}
open A154258.ResidueCertificate A154258.ResidueCertificate.Core
"""
        (output / (unit + ".lean")).write_text(header+clause+end)
        leaves.append(unit)
        order.append(unit)
    imports = "".join("public import "+u+"\n" for u in leaves)
    header = f"""module

prelude
{imports}import Init.RCases
@[expose] public section
set_option autoImplicit false
namespace {ns}
open A154258.ResidueCertificate A154258.ResidueCertificate.Core
"""
    (output / (prefix+".lean")).write_text(header + "\n".join(merges))
    order.append(prefix)
    (output / (prefix+"-order.txt")).write_text("\n".join(order)+"\n")


if __name__=="__main__":
    split(Path(sys.argv[1]),Path(sys.argv[2]))
