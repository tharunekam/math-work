"""Construct disjoint sign cases of H2 with explicit, independently checked RUP certificates."""
import argparse
import gzip
import hashlib
import json
import os
from contextlib import contextmanager
import random
import subprocess
import sys
import tempfile
from itertools import product
from pathlib import Path

WORKER = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(WORKER / "cert"), str(WORKER / "lean")]
import geometric_cnf
from assemble import TARGET, assemble
from replay import replay

TRIPLES = ((13, 14, 15), (1, 2, 3))
CASES = tuple(product((False, True), repeat=len(TRIPLES)))
PARENT = TARGET.rsplit(".", 1)[0]
OLD_TYPE = "OMA.R_" + PARENT.replace(".", "_") + ".H2"
def namespace(problem):
    return "OMA.R_" + problem.replace(".", "_")
PREREQUISITE = Path("reductions", PARENT + ".lean")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def condition(point, bit):
    return "g " + " ".join(map(str, point)) + " = " + str(bit).lower()


def reductions(parent, out):
    source = parent.read_text()
    start = source.index("def H2 : Prop :=")
    end = source.index("\n/-- Branch ", start)
    body = source[start:end].rstrip()
    conclusion = "  joined 4 4 ∨ joined 5 3"
    assert body.endswith(conclusion) and body.count(conclusion) == 1

    def emit(problem, parent_type, previous, new):
        new_patterns = tuple(product((False,True),repeat=len(new)))
        reduction_ns = namespace(problem+".R1")
        blocks = ["import OMAReductions." + parent_type.split(".")[1], "",
                  "/-! These consecutive-triple signs distinguish colorings in the true/false",
                  "case of Paulo Geyer's 16-point reduction. Their Boolean values exhaust the cases. -/",
                  "", "namespace " + reduction_ns, ""]
        names = []
        for num, bits in enumerate(new_patterns,1):
            names.append(f"H{num}")
            signs = [*previous, *zip(new,bits)]
            hypotheses = "".join("  "+condition(t,bit)+" →\n" for t,bit in signs)
            blocks += [body.replace("def H2 :", f"def H{num} :",1).replace(conclusion,hypotheses+conclusion), ""]
        old_args = ["hp","hnot5","hmono5","hnot6","hbase","hbranch"]+[f"p{i}" for i in range(len(previous))]
        new_args = [f"s{i}" for i in range(len(new))]
        blocks += ["theorem main : "+" → ".join([*names,parent_type])+" := by",
                   "  intro "+" ".join(n.lower() for n in names)+" g", "  dsimp only",
                   "  intro "+" ".join(old_args),
                   "  "+" <;> ".join("cases "+s+" : g "+" ".join(map(str,t)) for s,t in zip(new_args,new))]
        blocks += ["  · exact "+n.lower()+" g "+" ".join([*old_args,*new_args]) for n in names]
        blocks.extend(["", "end "+reduction_ns,""])
        path=out/(problem+".R1.lean")
        path.write_text("\n".join(blocks))
    out.mkdir(parents=True,exist_ok=True)
    emit(TARGET, OLD_TYPE, [], TRIPLES)


def leaf_id(number):
    return TARGET+f".R1.H{number}"



def specialize(source, number, bits):
    """Specialize the authenticated geometric bridge to one leaf, adding its two actual hypotheses."""
    problem = leaf_id(number)
    mod, name = problem.rsplit(".",1)
    typ = namespace(mod) + "." + name
    branch = " → ".join(condition(t,b) for t,b in zip(TRIPLES,bits))
    def once(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise ValueError("missing or ambiguous template boundary: " + old)
        source = source.replace(old, new, 1)
    once("import OMAReductions." + OLD_TYPE.split(".")[1], "import OMAReductions." + namespace(mod).split(".")[1])
    if source.count(OLD_TYPE) != 2:
        raise ValueError("expected the bridge and the public declaration")
    source = source.replace(OLD_TYPE,typ)
    once("((7,9,10),false)]", "((7,9,10),false),"+",".join(
         "(("+",".join(map(str,t))+"),"+str(b).lower()+")" for t,b in zip(TRIPLES,bits))+"]")
    once("g 7 9 10 = false → Outcome g", "g 7 9 10 = false → "+branch+" → Outcome g")
    once("intro hp no5 _ no6 hbase hbranch", "intro hp no5 _ no6 hbase hbranch s0 s1")
    once("h345 h101112 h7910 with", "h345 h101112 h7910 s0 s1 with")
    once("intro h hp h0 h1 h2 h3 h4 h5 h6", "intro h hp h0 h1 h2 h3 h4 h5 h6 h7 h8")
    once("hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>", "hu with "+" | ".join(["rfl"]*9)+" <;>")
    once("exact h4 | exact h5 | exact h6\n", "exact h4 | exact h5 | exact h6 | exact h7 | exact h8\n")
    return source


@contextmanager
def scratch_files(directory):
    names = ("case.cnf", "solver.lrat", "verified.lrat", "renamed.cnf", "renumbered.lrat")
    if hasattr(os, "memfd_create") and Path("/proc/self/fd").exists():
        handles = {}
        try:
            for name in names:
                handles[name] = os.memfd_create(name)
            yield {n: Path(f"/proc/self/fd/{fd}") for n,fd in handles.items()}
        finally:
            for fd in handles.values():
                os.close(fd)
    else:
        with tempfile.TemporaryDirectory(dir=directory) as tmp:
            yield {n: Path(tmp) / n for n in names}


def certify(args):
    bits = CASES[args.case-1]
    geometric_cnf.FIXED += tuple((*t,bit) for t,bit in zip(TRIPLES,bits))
    variables, rows = geometric_cnf.instance()
    args.output.mkdir(parents=True,exist_ok=True)
    leaf = args.output / f"H{args.case}"
    leaf.mkdir(exist_ok=True)
    with scratch_files(leaf) as scratch:
        cnf, raw, trimmed = (scratch[n] for n in ("case.cnf","solver.lrat","verified.lrat"))
        with cnf.open("w") as stream:
            print("p cnf",len(variables),len(rows),file=stream)
            for _, clause in rows:
                print(*clause,0,file=stream)
        mapped = cnf
        if args.permutation is not None:
            permutation=list(range(1,len(variables)+1))
            random.Random(args.permutation).shuffle(permutation)
            inverse={mapped:src for src,mapped in enumerate(permutation,1)}
            mapped=scratch["renamed.cnf"]
            with mapped.open("w") as dst:
                print("p cnf",len(variables),len(rows),file=dst)
                for _,clause in rows:
                    print(*(permutation[abs(lit)-1]*(1 if lit>0 else -1) for lit in clause),0,file=dst)
        cmd = [args.solver,"--plain","--stabilizeonly","--no-chrono","--no-binary","--lrat",f"--seed={args.seed}",mapped,raw]
        fds = tuple(int(p.name) for p in scratch.values()) if str(raw).startswith("/proc/self/fd/") else ()
        status = subprocess.run(cmd,stdout=subprocess.DEVNULL,pass_fds=fds)
        if status.returncode != 20:
            raise RuntimeError(f"unexpected solver exit {status.returncode}")
        if args.permutation is not None:
            restored=scratch["renumbered.lrat"]
            with raw.open() as src, restored.open("w") as dst:
                for line in src:
                    fields=line.split()
                    if fields[1]=="d":
                        continue
                    entry=list(map(int,fields))
                    end=entry.index(0,1)
                    print(entry[0],*(inverse[abs(x)]*(1 if x>0 else -1) for x in entry[1:end]),*entry[end:],file=dst)
            raw=restored
        replay(cnf,raw,trimmed)
        checked = subprocess.run([args.checker,cnf,trimmed],text=True,stdout=subprocess.PIPE,check=True,pass_fds=fds)
        if "c VERIFIED" not in checked.stdout:
            raise RuntimeError("LRAT verification failed")
        compressed = gzip.compress(trimmed.read_bytes(),mtime=0)
        certificate = leaf / "certificate.lrat.gz"
        certificate.write_bytes(compressed)
        base, stats = assemble(args.reference,certificate)
        candidate=specialize(base,args.case,bits).encode()
        dest=leaf/(leaf_id(args.case)+".lean")
        dest.write_bytes(candidate)
        receipt={"case":args.case,"extra_orientations":list(zip(TRIPLES,bits)),"seed":args.seed,"variable_permutation":args.permutation,
                 "replay_counts":dict(zip(("variables","source_clauses","learned_clauses","hints"),stats)),
                 "cnf_sha256":sha(cnf.read_bytes()),"certificate_sha256":sha(trimmed.read_bytes()),
                 "solver_exit":20,"lrat_check_exit":0,"lrat_check_stdout":checked.stdout,
                 "lean_sha256":sha(candidate),"lean_bytes":len(candidate),"lean_verdict":None}
        (leaf/"replay.json").write_text(json.dumps(receipt,indent=2)+"\n")
        print("H"+str(args.case),stats,len(candidate),flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    cmd=parser.add_subparsers(dest="command",required=True)
    split=cmd.add_parser("reduction");split.add_argument("parent",type=Path);split.add_argument("output",type=Path)
    cert=cmd.add_parser("certify");cert.add_argument("case",type=int,choices=range(1,5));cert.add_argument("--seed",type=int,default=0)
    cert.add_argument("--permutation",type=int)
    for key in ("solver","checker","reference","output"):
        cert.add_argument("--"+key,type=Path,required=True)
    args=parser.parse_args()
    if args.command=="reduction": reductions(args.parent,args.output)
    else: certify(args)
