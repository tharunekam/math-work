"""Name subexpressions of the original bit mask to bound peak elaboration memory."""
import argparse
import re
from pathlib import Path

def partition(source, output):
    contents=source.read_text()
    match=re.search(r"^def P : Nat := (.+)$",contents,re.M)
    word=re.compile(r"0x[0-9a-f]+")
    words=word.findall(match[1])
    assert words and all(len(w)==1026 for w in words[:-1])
    output.mkdir(parents=True,exist_ok=True)
    prefix=contents[:match.start()]
    after=contents[match.end():]
    modules=[]
    def make(vals,depth=0):
        if len(vals)==1:
            return vals[0]
        half=len(vals)//2
        inner=f"({make(vals[:half],depth+1)} ||| ({make(vals[half:],depth+1)} <<< {half*4096}))"
        if depth!=4:return inner
        idx=len(modules)
        name=f"WordPart{idx:02d}"
        ident=f"part{idx}"
        text=prefix+f"def {ident} : Nat := {inner}\n\nend A154258.Bits.Cert1000000\n"
        (output/(name+".lean")).write_text(text)
        modules.append((name,ident,inner))
        return ident
    result=make(words)
    expanded=result
    for _,ident,inner in reversed(modules):
        expanded=re.sub(r"\b"+ident+r"\b",lambda _:inner,expanded)
    assert expanded==match[1]
    joined=prefix.replace("public import BitSieveData","\n".join("public import "+name for name,_,_ in modules))
    (output/source.name).write_text(joined+"def P : Nat := "+result+after)
    return [name for name,_,_ in modules]

if __name__=="__main__":
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument("source",type=Path)
    arg.add_argument("output",type=Path)
    args=arg.parse_args()
    print("\n".join(partition(args.source,args.output)))
