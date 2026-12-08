from pathlib import Path
from hashlib import sha256
import importlib.util
import json
import lzma
import subprocess
import sys

def load_generator(file):
    raw = file.read_bytes()
    assert sha256(raw).hexdigest() == "ce465505b588d45978924df4f6f6e8e9730ee502da79d3795725275f1da4e158"
    spec = importlib.util.spec_from_file_location("rank13_shared_lrat", file)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)

    def edges(fixed):
        rows = set()
        for d in range(1, 30):
            for a in range(90 - 3*d):
                progression = range(a, a + 4*d, d)
                if all(i >= 45 or (fixed >> i) & 1 for i in progression):
                    rows.add(tuple(-(i-44) for i in progression if i >= 45))
        return sorted(rows)

    def make_fixed_cnf(fixed, target):
        # The upstream generator specializes at a suffix with all 22 front bits clear.
        # Reuse its complete cardinality circuit and specialize the progression rows here.
        variables, baseline = module.make_cnf(0, target)
        interior = edges(0)
        assert baseline[:len(interior)] == interior
        return variables, edges(fixed) + baseline[len(interior):]

    return make_fixed_cnf, module.check_rup

def first_ordinary():
    for suffix in range(1 << 23):
        if suffix.bit_count() != 13 or suffix == 2999143:
            continue
        if all(not (suffix & (suffix >> d) & (suffix >> (2*d)) & (suffix >> (3*d))) for d in range(1,8)):
            return suffix
    raise AssertionError("empty rank")

def main():
    # Input files describe the shared H1 DIMACS and strict positive-hint RUP rules.
    here = Path(__file__).resolve().parent
    source = Path(sys.argv[1]) if len(sys.argv)>1 else here.parents[2] / "suffix-fourteen/lrat/bounds.py"
    make_cnf, check_rup = load_generator(source)
    solver = sys.argv[2] if len(sys.argv)>2 else None
    cases = [(2999143, b) for b in (1,3,4,5)] + [(first_ordinary(), None)]
    rows=[]
    for suffix, site in cases:
        key = f"{suffix}-front-{site}" if site is not None else str(suffix)
        fixed = (suffix << 22) | (0 if site is None else 1 << site)
        target = 20
        variables, clauses = make_cnf(fixed, target)
        cnf=(f"p cnf {variables} {len(clauses)}\n" + "".join(" ".join(map(str,c))+" 0\n" for c in clauses)).encode()
        packed = here / (key + ".lrat.xz")
        if solver:
            import tempfile
            with tempfile.TemporaryDirectory() as folder:
                inp, out = Path(folder)/"formula.cnf", Path(folder)/"proof.lrat"
                inp.write_bytes(cnf)
                run=subprocess.run([solver,"--plain","--lrat","--no-binary",str(inp),str(out)],
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT,timeout=300)
                if run.returncode!=20:
                    raise RuntimeError(run.stdout[-1000:])
                raw=out.read_bytes()
            packed.write_bytes(lzma.compress(raw, preset=6))
        raw=lzma.decompress(packed.read_bytes())
        additions, hints=check_rup(clauses,raw)
        rows.append(dict(suffix=suffix,front_site=site,fixed_left=fixed,right_target=target,variables=variables,
                         clauses=len(clauses),cnf_sha256=sha256(cnf).hexdigest(),proof_sha256=sha256(raw).hexdigest(),
                         proof_bytes=len(raw),archive_bytes=packed.stat().st_size,archive_sha256=sha256(packed.read_bytes()).hexdigest(),
                         learned=additions,propagations=hints))
        print(key, additions, hints, flush=True)
    summary={"schema":1,"meaning":"UNSAT for 20 or more opposite points under these occupied left sites",
             "source_generator_sha256":"ce465505b588d45978924df4f6f6e8e9730ee502da79d3795725275f1da4e158","rows":rows}
    report=here/"manifest.json"
    if solver:
        report.write_text(json.dumps(summary,indent=2)+"\n")
    else:
        assert json.loads(report.read_bytes())==summary

if __name__=="__main__":
    main()
