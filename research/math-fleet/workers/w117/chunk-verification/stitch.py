"""Assemble original Green17 cut proofs from the archived block and its validated numeric module(s)."""
from pathlib import Path
import argparse
import hashlib
import re

STAND_SHA = "e6e7b74fb6ed720a8ceba5b0e8fe2860eb4241524c6e9f44f97c79d9ecbb4474"
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--base", action="store_true", help="Rebuild the six W02 lemmas against the shared state module.")
    parser.add_argument("--new-cut", type=int, help="Bind the numeric check to the archived mathematical statement.")
    args=parser.parse_args()
    data=args.input.read_bytes()
    if hashlib.sha256(data).hexdigest()!=STAND_SHA:
        raise ValueError("Unexpected archive source")
    src=data.decode()
    defs=list(re.finditer(r"(?m)^def s(\d+) : State := [^\n]*\n",src))
    blocks={i:src[m.end():(defs[i+1].start() if i<220 else src.index("\ndef eightSeeds :",m.end()))] for i,m in enumerate(defs)}
    cuts={n:[int(v) for v in re.findall(r"s(\d+)",re.search(r"refuteChunk s\d+ \[([^]]*)\]",b)[1])] for n,b in blocks.items()}
    if args.base:
        if args.new_cut is not None:
            raise ValueError("Choose the base or one new cut")
        ids=list(range(6))
        text="import GreenStates\nnamespace GreenHitting\n"+"".join(blocks[n] for n in ids)
    else:
        n=args.new_cut
        if n is None or not 6<=n<=220 or not cuts[n]:
            raise ValueError("Choose a new cut with original dependencies")
        deps=[f"GreenChunk{n:03}"]
        if any(v<6 for v in cuts[n]):
            deps.append("GreenPriorCuts")
        for v in cuts[n]:
            if v>=6:
                deps.append(("GreenBound" if cuts[v] else "GreenChunk")+f"{v:03}")
        text="".join("import "+i+"\n" for i in dict.fromkeys(deps))+"namespace GreenHitting\n"+blocks[n].replace("(by decide +kernel)",f"chunkCheck{n}")
        ids=[n]
    text+="end GreenHitting\n"+"".join(f"#print axioms GreenHitting.p{i}\n" for i in ids)
    args.output.write_text(text)
if __name__=="__main__":
    main()
