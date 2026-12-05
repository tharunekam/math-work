"""Check all 1,011 distributed 21-point profiles using a single sound numeric tree format."""
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"erasures"))
from verify import all_rows,verify_tree
sys.path.insert(0,str(HERE.parent/"unit"))
from render import geometry,uses

spec=importlib.util.spec_from_file_location("stock_pinned",HERE.parent/"extrema"/"check.py")
stock=importlib.util.module_from_spec(spec)
spec.loader.exec_module(stock)
NS="Erdos142Interval90.UnitCover.Spread"
FLAGS="set_option maxRecDepth 65536\nset_option maxHeartbeats 0\n"


def header(modules):
    return "".join("import "+m+"\n" for m in modules)+f"\nnamespace {NS}\nopen FourTermInterval FourTermInterval.Extrema\n"+FLAGS


def main(build):
    sys.set_int_max_str_digits(0)
    assert json.loads((build/"plan.json").read_bytes())["worker"]=="fc105956bbf4a0a863ba88fad6ab32f2a39f6081"
    ver=subprocess.check_output(["lean","+"+stock.PIN,"--version"],text=True).strip()
    assert stock.COMPILER in ver
    d=HERE.parent/"erasures"/"spread21"
    original=json.loads((d/"receipt.json").read_bytes())
    raw=gzip.decompress((d/"physical-trees.jsonl.gz").read_bytes())
    assert hashlib.sha256(raw).hexdigest()==original["trace_sha256"]
    tape=(d/"source-masks.txt").read_bytes()
    assert hashlib.sha256(tape).hexdigest()==original["words_sha256"]
    masks=list(map(int,tape.splitlines()))
    pairs=[json.loads(line) for line in raw.splitlines()]
    assert [x[0] for x in pairs]==masks and len(set(masks))==1011
    checked=all_rows();lengths=[verify_tree(tree,m,19,checked) for m,tree in pairs]
    assert all(m.bit_count()==21 for m in masks)
    assert sum(n for n,_ in lengths)==16195 and sum(n for _,n in lengths)==8603
    for source in [HERE.parent/"unit"/"UnitCover.lean",HERE/"PhysicalTree.lean"]:
        shutil.copyfile(source,build/source.name)
        stock.kernel(build,source.stem)

    def write(name,deps,data):
        (build/(name+".lean")).write_text(header(deps)+data+f"\nend {NS}\n")

    def compile_parallel(names):
        with ThreadPoolExecutor(max_workers=2) as pool:
            list(pool.map(lambda x:stock.kernel(build,x),names))

    needed=sorted(set().union(*(uses(t) for _,t in pairs)))
    physical=geometry()
    mapping={old:i for i,old in enumerate(needed)}
    modules=[]
    for pos in range(0,len(needed),40):
        name=f"PhysicalAtoms{pos//40:03}"
        atoms=[]
        for old in needed[pos:pos+40]:
            a,d,w,c,bits=physical[old]
            atoms.append(f"def cell{mapping[old]} : Cell := fromWindow ⟨{a},{d},{w},{c},1⟩ {bits} "
                         "(by decide +kernel) (by decide +kernel)")
        write(name,["PhysicalTree"],"\n\n".join(atoms))
        modules.append(name)
    compile_parallel(modules)
    literal=", ".join(f"cell{i}" for i in range(len(needed)))
    packed_bits=sum(physical[i][4]<<(90*j) for j,i in enumerate(needed))
    packed_caps=sum(physical[i][3]<<(5*j) for j,i in enumerate(needed))
    assert all((packed_bits>>(90*j))%2**90==physical[i][4] and
               (packed_caps>>(5*j))%32==physical[i][3] for j,i in enumerate(needed))
    bank_source=(f"private def cells : Array Cell := #[{literal}]\n\n"
        f"private def rowBits (i : Nat) := ({packed_bits} >>> (90*i)) % 2^90\n"
        f"private def rowCap (i : Nat) := ({packed_caps} >>> (5*i)) % 32\n"
        "private def original (i : Nat) : Cell := cells[i]?.getD cell0\n\n"
        f"private theorem table : ∀ j : Fin {len(needed)},\n"
        "    rowBits j.val = (original j.val).bits ∧ rowCap j.val = (original j.val).cap := by\n"
        "  decide +kernel\n\n"
        "def bank (i : Nat) : Cell where\n"
        f"  bits := rowBits (i%{len(needed)})\n"
        f"  cap := rowCap (i%{len(needed)})\n"
        "  sound := by\n"
        "    intro s free\n"
        f"    have exactRow := table ⟨i%{len(needed)},Nat.mod_lt _ (by decide)⟩\n"
        "    rw [exactRow.1,exactRow.2]\n"
        f"    exact (original (i%{len(needed)})).sound s free\n")
    write("PhysicalBank",modules,bank_source)
    stock.kernel(build,"PhysicalBank")

    def expr(t):
        if t[0]=="s":
            _,i,on,off=t
            assert 0<=i<45
            return f"(.splitAt {45+i} {expr(on)} {expr(off)})"
        _,den,ids=t
        if den==0:
            assert len(ids)==1
            return f"(.conflict {mapping[ids[0]]})"
        assert den==1
        return "(.packing ["+",".join(str(mapping[i]) for i in ids)+"])"

    certificates=[]
    for pos in range(0,len(pairs),12):
        nm=f"PhysicalGroup{pos//12:03}"
        group=pairs[pos:pos+12]
        dataset=",\n  ".join(f"({m},{expr(t)})" for m,t in group)
        text=(f"namespace {nm}\n\nprivate def records : List (Nat × PhysicalTree) := [\n  {dataset}]\n\n"
              "def words := records.map Prod.fst\n\n"
              "private theorem verified : checkedRecords bank records = true := by decide +kernel\n\n"
              "theorem all : BoundFor words := by\n  intro s free member\n"
              "  exact checked_family verified free member\n\nend "+nm+"\n")
        write(nm,["PhysicalBank"],text)
        certificates.append(nm)
    compile_parallel(certificates)
    def join(nm,groups):
        words=" ++ ".join(x+".words" for x in groups)
        term=groups[-1]+".all"
        for group in reversed(groups[:-1]):
            term=f"join_families {group}.all ({term})"
        write(nm,groups,f"namespace {nm}\n\ndef words := {words}\n\ntheorem all : BoundFor words := {term}\n\nend {nm}\n")
        stock.kernel(build,nm)
    roots=[]
    for i in range(0,len(certificates),9):
        nm=f"PhysicalJoin{i//9:02}"
        join(nm,certificates[i:i+9]);roots.append(nm)
    join("PhysicalSpread1011",roots)
    audited=stock.audit(build,"AuditPhysical1011",[
       ("PhysicalTree","Erdos142Interval90.UnitCover."+n) for n in ("fastPopulation_eq","PhysicalTree.sound","checked_family","join_families")]
       +[("PhysicalSpread1011",NS+".PhysicalSpread1011.all")])
    record=dict(worker=os.environ["GITHUB_SHA"],compiler=ver,source_sha256=original["trace_sha256"],profiles=len(pairs),rows=len(needed),
                nodes=16195,leaves=8603,groups=len(certificates),exports=audited,exit_status=0,
                sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(build.glob("Physical*.lean"))})
    (build/"forest-result.json").write_text(json.dumps(record,indent=2)+"\n")
    print(json.dumps({k:v for k,v in record.items() if k!="sources"},indent=2),flush=True)


if __name__=="__main__":
    main(Path(sys.argv[1]).resolve())
