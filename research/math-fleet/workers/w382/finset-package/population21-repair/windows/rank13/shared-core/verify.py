"""Check the inclusion-minimal eight-site core that covers 469 physical suffixes."""
from pathlib import Path
from hashlib import sha256
import importlib.util
import json
import lzma
import subprocess
import sys
import tempfile

CORE = 7473171
DELETIONS = {0:30261503476328, 1:29785121102184, 4:24862773891100,
             11:30284808455580, 17:24966914206316, 20:29097350705806,
             21:16230253937073, 22:24863813673562}


def free(word, width):
    return all(not(word & (word >> d) & (word >> (2*d)) & (word >> (3*d)))
               for d in range(1,(width-1)//3+1))


def main():
    here = Path(__file__).resolve().parent
    checker = Path(sys.argv[1]) if len(sys.argv)>1 else here.parent/"lrat"/"verify.py"
    template = Path(sys.argv[2]) if len(sys.argv)>2 else here.parents[2]/"suffix-fourteen"/"lrat"/"bounds.py"
    spec = importlib.util.spec_from_file_location("rank13_lrat", checker)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    build, check = module.load_generator(template)
    assert sorted(DELETIONS)==[i for i in range(23) if CORE>>i&1]
    for site, opposite in DELETIONS.items():
        sub=CORE^(1<<site)
        assert opposite.bit_count()>=20 and free((sub<<22)|(opposite<<45),90)
    counts={}
    mask=((1<<23)-1)^CORE
    added=mask
    while True:
        word=CORE|added
        if free(word,23):
            k=word.bit_count()
            counts[k]=counts.get(k,0)+1
        if added==0:
            break
        added=(added-1)&mask
    assert counts=={8:1,9:13,10:67,11:161,12:168,13:58,14:1}
    variables, clauses=build(CORE<<22,20)
    dimacs=(f"p cnf {variables} {len(clauses)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in clauses)).encode()
    archive=here/f"{CORE}.lrat.xz"
    if len(sys.argv)>3:
        with tempfile.TemporaryDirectory() as folder:
            inp=Path(folder)/"fixed.cnf"
            out=Path(folder)/"fixed.lrat"
            inp.write_bytes(dimacs)
            r=subprocess.run([sys.argv[3],"--plain","--lrat","--no-binary",str(inp),str(out)],capture_output=True,timeout=240)
            if r.returncode!=20:
                raise ValueError(r.stdout[-1000:])
            archive.write_bytes(lzma.compress(out.read_bytes(),preset=6))
    raw=lzma.decompress(archive.read_bytes())
    learned,hints=check(clauses,raw)
    receipt={"suffix_core":CORE,"fixed_left":CORE<<22,"right_target":20,"variables":variables,
             "clauses":len(clauses),"covered_suffixes_by_population":counts,
             "counterexamples_after_deleting_one_core_site":DELETIONS,
             "cnf_sha256":sha256(dimacs).hexdigest(),"lrat_sha256":sha256(raw).hexdigest(),
             "archive_sha256":sha256(archive.read_bytes()).hexdigest(),"proof_bytes":len(raw),
             "archive_bytes":archive.stat().st_size,"learned":learned,"propagations":hints}
    report=here/"manifest.json"
    pretty=json.dumps(receipt,indent=2,sort_keys=True)+"\n"
    if len(sys.argv)>3:report.write_text(pretty)
    else:assert report.read_text()==pretty
    print(pretty)

if __name__=="__main__":
    main()
