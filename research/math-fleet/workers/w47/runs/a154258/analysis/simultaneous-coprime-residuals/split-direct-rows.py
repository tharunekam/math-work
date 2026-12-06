"""Split each finite witness block into independent kernel-verified subranges."""

import re
import sys
from pathlib import Path


def split(source, out):
    text = source.read_text()
    header, tail = text.split("\ntheorem ", 1)
    clauses = ["theorem " + s for s in tail.split("\ntheorem ")]
    ns = next(s.split("namespace ",1)[1] for s in header.splitlines() if s.startswith("namespace "))
    end = f"\nend {ns}\n"
    core = source.stem
    leaves, joins = [], []
    for c in clauses:
        if "checkedRange_of_all" not in c:
            joins.append(c)
            continue
        name = re.match(r"theorem direct_(\d+)_(\d+)",c)
        leaf = core+"Part"+name[1]+"To"+name[2]
        (out/(leaf+'.lean')).write_text(header+"\n"+c.split(end)[0]+end)
        leaves.append(leaf)
    imports="".join("public import "+v+"\n" for v in leaves)
    result=header.replace("@[expose]",imports+"@[expose]")+"\n"+"\n".join(joins)
    if not joins:result+=end
    (out/source.name).write_text(result)
    return leaves+[core]


if __name__=="__main__":
    k,old,new=sys.argv[1],Path(sys.argv[2]),Path(sys.argv[3])
    new.mkdir(exist_ok=True)
    units=(old/("core-small-"+k+"-order.txt")).read_text().splitlines()
    result=[]
    for u in units:
        if "Rows" in u:
            result+=split(old/(u+".lean"),new)
        else:
            result.append(u)
    (new/("core-small-"+k+"-order.txt")).write_text("\n".join(result)+"\n")
