"""Render one certified orientation case using the W116 kernel and inspect every emitted table."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip
import json
import re
import sys

from partition_h2 import blob, validate_parent

HERE = Path(__file__).resolve().parent
W116 = {
    "case_spec.py":"e67b8f3d99eb7f2c2c9316b0229a0b9be15b1a52",
    "checker.lean.in":"9fac1b17d6c59e2451fe0fdcb6fa54d4316fe3ca",
    "finite_case.py":"0cb5cd6107f7e28c3599662edfe1552baaa70d3c",
    "generate_proof.py":"2476ee7183ccaf05e544b2b61e1373d270e422d5",
    "verify_payload.py":"c4f919eff0a3b8ab4ce75407590715c5a420799b",
}


def select_core(trace, case, directory, generate):
    rows = {}
    opener = gzip.open if trace.suffix == ".gz" else open
    digest = sha256()
    final = None
    with opener(trace,"rb") as inp:
        for line in inp:
            digest.update(line)
            fields = line.split()
            if not fields or fields[0] == b"c" or fields[1] == b"d":
                continue
            values = list(map(int,fields))
            ident = values[0]
            split = values.index(0,1)
            clause,hints = values[1:split],values[split+1:-1]
            if ident in rows or values[-1] != 0 or not hints or not all(0 < h < ident for h in hints):
                raise ValueError("invalid or untrimmed positive-RUP input")
            if any(not 1 <= abs(lit) <= 560 for lit in clause):
                raise ValueError("unexpected learned variable")
            rows[ident] = (clause,hints)
            if not clause:
                final = ident
    if final is None:
        raise ValueError("missing final contradiction")
    pending, needed = [final], set()
    while pending:
        ident = pending.pop()
        if ident in needed:
            continue
        needed.add(ident)
        if ident in rows:
            pending.extend(rows[ident][1])
    initial = needed-rows.keys()
    derived = sorted(needed-initial)
    original = {}
    with (directory/"original_core.jsonl").open("w") as out:
        for n,(kind,points,lits) in enumerate(generate(case),1):
            if n in initial:
                original[n] = lits
                print(json.dumps(dict(id=n,kind=kind,points=points,lits=lits),separators=(",",":")),file=out)
    if set(original) != initial or n >= min(derived):
        raise ValueError("trace references nonexistent or colliding geometric input")
    if len(needed) >= 16384:
        raise ValueError(f"{len(needed)} total core rows exceed fixed W116 14-bit address space")
    with (directory/"trim.lrat").open("w") as out:
        for ident in derived:
            clause,hints = rows[ident]
            forced = {-lit for lit in clause}
            for i,h in enumerate(hints):
                old = original[h]
                if any(lit in forced for lit in old):
                    raise ValueError(f"already satisfied antecedent in row {ident}")
                left = {lit for lit in old if -lit not in forced}
                if i+1 == len(hints):
                    if left:
                        raise ValueError(f"last antecedent is not conflicting in row {ident}")
                elif len(left) == 1:
                    forced.update(left)
                else:
                    raise ValueError(f"nonunit intermediate in row {ident}")
            original[ident] = clause
            print(ident,*clause,0,*hints,0,file=out)
    return digest.hexdigest(),n

def serial_rows(text):
    start = text.index('set_option maxRecDepth', text.index('private abbrev batch'))
    end = text.index('private theorem core_false', start)
    rows = re.findall(r'private theorem row(\d+) : (batch \d+ \d+ = true) := by decide \+kernel', text[start:end])
    tail = text[end:]
    for index, proposition in rows:
        use = f'  have s{index} := step '
        assert tail.count(use) == 1
        tail = tail.replace(use, f'  have row{index} : {proposition} := by decide +kernel\n' + use)
    return text[:start] + 'set_option maxRecDepth 10000 in\nset_option maxHeartbeats 12000000 in\n' + tail



def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("case",type=Path)
    p.add_argument("trace",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--parent",type=Path,required=True)
    p.add_argument("--support",type=Path,default=HERE/"support")
    p.add_argument("--template",type=Path,default=HERE/"support"/"sibling.lean")
    p.add_argument("--receipt",type=Path,required=True)
    args = p.parse_args()
    global_case,_ = validate_parent(args.parent)
    cfg = json.loads(args.case.read_text())
    if cfg["anchors"][:7] != global_case["anchors"]:
        raise ValueError("the seven registered signs or their witnesses changed")
    for name,sha in W116.items():
        if blob((args.support/name).read_bytes()) != sha:
            raise ValueError(f"unexpected W116 support: {name}")
    sys.path.insert(0,str(args.support.resolve()))
    from case_spec import CaseSpec
    from finite_case import generate
    from generate_proof import read_template,preamble,make_data,endmatter
    from verify_payload import check
    case = CaseSpec.load(args.case)
    if args.output.name != case.problem+".lean":
        raise ValueError("target output filename differs from the case")
    template = read_template(args.template)
    with TemporaryDirectory() as raw:
        tmp = Path(raw)
        digest,n = select_core(args.trace,case,tmp,generate)
        source = serial_rows(preamble(template,case)+make_data(tmp,case)+endmatter(template,case))
        checks = check(case,tmp,source)
        data = source.encode("utf-8")
        if len(data) > 524288:
            raise ValueError(f"generated {len(data)} bytes exceeds the official size limit")
        if any(re.search(r"\b"+w+r"\b",source) for w in ("sorry","admit","axiom","native_decide")):
            raise ValueError("unexpected declaration or tactic")
        if source.count("theorem OMA.solution : "+case.target+" := by") != 1:
            raise ValueError("declaration identity mismatch")
        args.output.parent.mkdir(parents=True,exist_ok=True)
        args.output.write_bytes(data)
        result = dict(case=case.problem,bytes=len(data),source_sha256=sha256(data).hexdigest(),
                      git_blob=blob(data),parent_blob=blob(args.parent.read_bytes()),case_blob=blob(args.case.read_bytes()),
                      lrat_sha256=digest,geometric_input_rows=n,**checks)
        args.receipt.parent.mkdir(parents=True,exist_ok=True)
        args.receipt.write_text(json.dumps(result,indent=2)+"\n")
        print(json.dumps(result))

if __name__ == "__main__":
    main()
