"""Adverse-case tests of SOURCE_CLEAN controls; never runs Lean."""
import argparse
import copy
import importlib.util
import json
from pathlib import Path
import tempfile

def main():
    cli=argparse.ArgumentParser()
    for name in ("packet","source","temporary"):
        cli.add_argument("--"+name,type=Path,required=True)
    args=cli.parse_args()
    spec=importlib.util.spec_from_file_location("sourceclean_check",args.packet/"check.py")
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    requests={q:json.loads((args.packet/f"quadrant{q}.request.json").read_bytes()) for q in (3,4)}
    passed=[]
    def refuse(label,call):
        try: call()
        except ValueError: passed.append(label)
        else: raise AssertionError("Invalid input accepted: "+label)
    for q,r in requests.items(): m.validate_graph(r["modules"],q)
    for kind in ("duplicate","forward_cycle","foreign","source_cap","count","audit_order"):
        rows=copy.deepcopy(requests[4]["modules"])
        if kind=="duplicate": rows[8]["module"]=rows[7]["module"]
        elif kind=="forward_cycle": rows[0]["imports"]=[rows[-1]["module"]]
        elif kind=="foreign": rows[0]["imports"]=["Injected.Module"]
        elif kind=="source_cap": rows[2]["bytes"]=524289
        elif kind=="count": rows.pop(8)
        else: rows[-1],rows[-2]=rows[-2],rows[-1]
        refuse(kind,lambda:m.validate_graph(rows,4))
    with tempfile.TemporaryDirectory(dir=args.temporary) as td:
        root=Path(td).resolve()
        for q,r in requests.items():
            row,audit=r["modules"][-1],r["audit"]
            original=args.source/row["source_path"]
            assert m.fingerprint(original)==m.pin(row)
            src=root/(audit["module"]+".lean")
            src.write_bytes(original.read_bytes())
            positions=m.audit_source(src,audit)
            assert len(positions)==(5 if q==3 else 4)
            stdout,stderr=root/"stdout",root/"stderr"
            stderr.write_bytes(b"")
            messages=[{"severity":"information","fileName":str(src),"pos":{"line":line,"column":0},
                       "data":"'"+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]"}
                      for line,name in positions]
            def write(ms): stdout.write_text("".join(json.dumps(x)+"\n" for x in ms))
            write(messages)
            m.parse_diagnostics(stdout,stderr,src,audit)
            bad=copy.deepcopy(messages)
            bad[-1]["data"]=bad[-1]["data"].replace("Quot.sound","sorryAx")
            write(bad)
            refuse(f"q{q}_forbidden_axiom",lambda:m.parse_diagnostics(stdout,stderr,src,audit))
            bad=copy.deepcopy(messages)
            bad[-1]["pos"]["line"]+=1
            write(bad)
            refuse(f"q{q}_wrong_position",lambda:m.parse_diagnostics(stdout,stderr,src,audit))
            write(messages[:-1])
            refuse(f"q{q}_missing_report",lambda:m.parse_diagnostics(stdout,stderr,src,audit))
            altered=copy.deepcopy(audit)
            altered["examples"][-1]["type"]="False"
            refuse(f"q{q}_changed_literal_type",lambda:m.audit_source(src,altered))
            src.write_bytes(original.read_bytes()+b" ")
            assert m.fingerprint(src)!=m.pin(row)
            passed.append(f"q{q}_changed_source_detected")
        obj=root/"One.olean"
        obj.write_bytes(b"olean123")
        companion=root/"One.olean.private"
        companion.write_bytes(b"private")
        before=m.family(obj)
        companion.write_bytes(b"tampered")
        assert m.family(obj)!=before
        passed.append("companion_mutation")
        (root/"One.olean.extra").write_bytes(b"extra")
        assert set(m.family(obj))=={"One.olean","One.olean.private","One.olean.extra"}
        passed.append("extra_companion_visible")
        assert str(m.module_path("FormalConjectures.ErdosProblems.\u00ab107\u00bb"))=="FormalConjectures/ErdosProblems/107"
        passed.append("quoted_numeric_boundary")
        formal,build,sdk=root/"formal",root/"build",root/"sdk"
        lib,std=formal/".lake/build/lib/lean",sdk/"lib/lean"
        raw,roots=m.search_roots(build,formal,sdk,str(lib)+":"+str(std),[])
        assert raw==[build,lib,std,std] and roots==[build,lib,std]
        passed.append("sdk_root_order_preserving_deduplication")
        refuse("foreign_search_root",lambda:m.search_roots(build,formal,sdk,str(root/"foreign"),[]))
        lib.mkdir(parents=True)
        (lib/"Unbuilt.olean").write_bytes(b"olean")
        refuse("candidate_fallback",lambda:m.reject_candidate_fallback({"Unbuilt"},roots))
    print(json.dumps({"schema":"e107-source-clean-static-test-result-v1","result":"PASS",
                      "driver":m.fingerprint(args.packet/"check.py"),
                      "positive_graphs":[27,20],"literal_examples":[5,4],
                      "adverse_and_boundary_checks":passed,
                      "lean_executed":False,"proof_acceptance":False},sort_keys=True))
    return 0

if __name__=="__main__":
    raise SystemExit(main())
