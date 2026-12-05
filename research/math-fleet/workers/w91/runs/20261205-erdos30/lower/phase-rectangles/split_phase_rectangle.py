#!/usr/bin/env python3
"""Split closed row checks while retaining the same final Lean declarations."""
import argparse
import re
from pathlib import Path

from generate_phase_blocks import write

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("source",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--checks-per-file",type=int,default=8)
    a=ap.parse_args()
    src=a.source.read_text()
    stem=a.source.stem
    q=int(re.fullmatch(r"PhaseRectangle(\d+)",stem)[1])
    if a.checks_per_file<1:
        ap.error("checks-per-file must be positive")
    ns=f"W91.{stem}"
    imports=src.split("namespace ",1)[0].strip()
    body=src.split("private abbrev F :=",1)[1]
    initial="abbrev F :="+body.split("private def g0 ",1)[0]
    tail=body[body.index("private def chunks"):]
    groupdefs=re.findall(r"^private def (g\d+) : (.+)$",src,re.M)
    checks=re.findall(r"^private theorem (h\d+) : (.+)$",src,re.M)
    if len(checks)!=len(groupdefs) or not checks:
        raise ValueError("unmatched group declarations")
    header=f"namespace {ns}\n\nopen W91.BosePhaseLaps W91.BosePhaseRectangles W91.CertifiedPhasePrimeRows\n\nset_option maxRecDepth 16000\n\nlocal instance : Fact (Nat.Prime {q}) := ⟨by decide⟩\n\n"
    end=f"\nend {ns}\n"
    a.output.mkdir(parents=True,exist_ok=True)
    dataname=stem+"Data"
    data=imports+"\n\n"+header+initial.replace("private abbrev ","abbrev ").replace("private def ","def ")
    data+="\n".join("def "+name+" : "+decl for name,decl in groupdefs)+"\n"+end
    write(a.output/(dataname+".lean"),data)
    shards=[]
    for i in range(0,len(checks),a.checks_per_file):
        name=stem+f"Checks{i//a.checks_per_file:02d}"
        shards.append(name)
        chunk=checks[i:i+a.checks_per_file]
        line="\n\n".join("theorem "+n+" : "+d for n,d in chunk)
        write(a.output/(name+".lean"),"import "+dataname+"\n\n"+header+line+"\n"+end)
    write(a.output/(stem+".lean"),"\n".join("import "+n for n in shards)+"\n\n"+header+tail)

if __name__=="__main__":
    main()
