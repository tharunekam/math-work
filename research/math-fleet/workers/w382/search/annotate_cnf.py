"""Match DIMACS clauses with their exact geometric, counter, target and support origins."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys


def build(n,k,supports):
    tags=[("point",i) for i in range(n)]
    numbers={tag:i+1 for i,tag in enumerate(tags)}
    clauses=[]
    def cut(i,j):
        return True if j==0 else False if j>i else ("threshold",i,j)
    def add(origin,literals):
        row=[]
        for atom,sign in literals:
            if type(atom) is bool:
                if atom==sign:return
            else:
                v=numbers[atom]
                row.append(v if sign else -v)
        clauses.append((origin,row))
    for d in range(1,(n-1)//3+1):
        for a in range(n-3*d):
            add(("progression",a,d),[(("point",a+j*d),False) for j in range(4)])
    for length in range(1,n+1):
        i=length-1;x=("point",i)
        for count in range(1,min(length,k)+1):
            j=count-1;z=cut(length,count)
            assert z not in numbers
            tags.append(z);numbers[z]=len(tags)
            a=cut(i,count);b=cut(i,j)
            for mode,pairs in [("inheritPos",[(a,False),(z,True)]),("extendPos",[(b,False),(x,False),(z,True)]),
                    ("sourceNeg",[(z,False),(a,True),(b,True)]),("pointNeg",[(z,False),(a,True),(x,True)])]:
                add(("counter",i,j,mode),pairs)
    add(("target",),[(cut(n,k),True)])
    for m in supports:
        assert 0<=m<1<<n and m.bit_count()==k
        add(("excluded",m),[(("point",i),False) for i in range(n) if m>>i & 1])
    return tags,clauses


def dimacs(tags,rows):
    return ("p cnf "+str(len(tags))+" "+str(len(rows))+"\n"+"".join(
        " ".join(map(str,clause))+" 0\n" for _,clause in rows)).encode()


def origin_text(o):
    if o[0]=="counter": return f".counter {o[1]} {o[2]} .{o[3]}"
    return "."+o[0]+(" "+" ".join(map(str,o[1:])) if len(o)>1 else "")


def atom_text(tag):
    return "."+tag[0]+" "+" ".join(map(str,tag[1:]))


def action_text(line):
    a=line.split()
    if not a:return None
    if a[1]=="d":return ".del #["+"," .join(a[2:-1])+"]"
    stop=a.index("0",1)
    hints=a[stop+1:-1]
    assert all(int(h)>0 for h in hints)
    tail="#["+",".join(hints)+"]"
    if stop==1:return f".addEmpty {a[0]} {tail}"
    return f".addRup {a[0]} #["+ ", ".join(a[1:stop])+"] "+tail


def sample(n,k,work,solver,checker):
    from dense_catalogue import high_masks
    from rup_resolution import convert
    import subprocess
    work.mkdir(exist_ok=True,parents=True)
    supports=list(high_masks(n,k))
    tags,rows=build(n,k,supports)
    f=work/"sample.cnf";f.write_bytes(dimacs(tags,rows))
    proof=work/"sample.lrat"
    solve=subprocess.run([solver,"--plain","--lrat","--no-binary","-q",f,proof],capture_output=True)
    assert solve.returncode==20 and b"s UNSATISFIABLE" in solve.stdout
    checked=subprocess.run([checker,f,proof],capture_output=True)
    assert checked.returncode==0 and b"VERIFIED" in checked.stdout
    chains,chain_stats=convert(f,proof)
    data=["import ResolutionBridge","","namespace Erdos142Interval90.CatalogueSample",
        "open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CatalogueCNF",
        "set_option maxHeartbeats 0","set_option maxRecDepth 32768","",
        "def wireTable : Array Atom := #["+ ", ".join(map(atom_text,tags))+"]",
        "def tags (i : Nat) : Atom := wireTable[i]?.getD (.point 0)",
        "def supports : List Nat := "+str(supports),"", "def rows : List MarkedRow := ["]
    formatted=[]
    for origin,clause in rows:
        code="["+", ".join(f"({abs(v)-1},{str(v>0).lower()})" for v in clause)+"]"
        formatted.append(f"  ({origin_text(origin)}, {code})")
    data += [",\n".join(formatted)+"]","",
         "def chains : Array (List Nat) := #[",
         ",\n".join("  "+str(row) for row in chains)+"]",
         "def parents (i : Nat) : List Nat := chains[i]?.getD []",
         "abbrev f := numericFormula rows","",
         f"private theorem origins_ok : rows.all (annotation {n} {k} supports tags) = true := by decide +kernel",
         "open Erdos142Interval90.Resolution",
         f"private theorem refuted : f.Unsat := unsat_of_replay f parents {len(chains)} {len(rows)+len(chains)-1} (by decide +kernel)","",
         f"theorem complete {{s : Nat → Bool}} (free : Free s {n}) (enough : {k} ≤ count s 0 {n}) :",
         f"    ∃ m ∈ supports, Contains s {n} m :=",
         "  cover_rows_of_unsat rows tags origins_ok refuted free enough","","#print axioms complete","",
         "end Erdos142Interval90.CatalogueSample",""]
    result=work/"CatalogueSample.lean";result.write_text("\n".join(data))
    return {"n":n,"threshold":k,"supports":supports,"variables":len(tags),"clauses":len(rows),
            "cnf_sha256":sha256(f.read_bytes()).hexdigest(),"certificate_sha256":sha256(proof.read_bytes()).hexdigest(),
            "lean_sha256":sha256(result.read_bytes()).hexdigest(),"resolution":chain_stats,"solver_exit":20,"solver_stdout":solve.stdout.decode(),
            "lrat_check_exit":0,"lrat_check_stdout":checked.stdout.decode()}


if __name__=="__main__":
    if sys.argv[1]=="original":
        src=Path(sys.argv[2]);tags,rows=build(45,23,list(map(int,src.read_text().splitlines())))
        reencoded=dimacs(tags,rows);reference=Path(sys.argv[3]).read_bytes()
        assert reencoded==reference
        print(json.dumps({"variables":len(tags),"clauses":len(rows),"cnf_sha256":sha256(reference).hexdigest(),
            "origins":Counter(origin[0] for origin,_ in rows),
            "tags_sha256":sha256(json.dumps(tags,separators=(",",":")).encode()).hexdigest(),
            "annotated_clauses_sha256":sha256(json.dumps(rows,separators=(",",":")).encode()).hexdigest()},indent=2))
    elif sys.argv[1]=="sample":
        print(json.dumps(sample(int(sys.argv[2]),int(sys.argv[3]),Path(sys.argv[4]),Path(sys.argv[5]).resolve(),
            Path(sys.argv[6]).resolve()),indent=2))
