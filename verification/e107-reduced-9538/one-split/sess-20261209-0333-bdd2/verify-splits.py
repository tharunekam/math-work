"""Generate and verify one-split resolution certificates against the original row table."""
from pathlib import Path
import argparse, concurrent.futures, datetime, hashlib, json, os, re, subprocess, time

def sha(data):
    return hashlib.sha256(data).hexdigest()

def check_module(module):
    checks = []
    for name, args in [(module, ["lean","-j1","-DElab.async=false","-DwarningAsError=true","-o",module+".olean",module+".lean"]),
                       (module+".kernel", ["leanchecker","-v",module])]:
        started=time.monotonic()
        with open(name+".log", "w") as log:
            rc=subprocess.run(args, stdout=log, stderr=subprocess.STDOUT).returncode
        checks.append({"command":args,"exit":rc,"seconds":round(time.monotonic()-started,3),"output":Path(name+".log").read_text(errors="replace")})
        if rc: break
    return {"source_sha256":sha(Path(module+".lean").read_bytes()),"checks":checks}

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("packet",type=Path)
    parser.add_argument("registered_source",type=Path)
    parser.add_argument("--workers",type=int,default=2)
    args=parser.parse_args()
    raw=args.registered_source.read_bytes()
    data=json.loads(args.packet.read_bytes())
    assert sha(raw)==data["sources"]["final"]=="af6d6b48dae8b7fcdbd35a570a155189585e9195ecea82a47cf3abfbc35a88c8"
    assert data["rowLayout"]=={"selected":[0,9537],"caseUnits":[9538,9551],"splitUnit":9552}
    assert data["zeroBasedRows"] is True
    words=re.findall(r"^private def validWords : Array Nat := (#\[[0-9,]+\])$",raw.decode(),re.M)
    assert len(words)==1
    exact=[int(w) for w in words[0][2:-1].split(",")]
    assert len(exact)==990 and len(set(exact))==990
    Path("PackedCaseWords.lean").write_text("import PackedDecision\nnamespace E107.PackedDecision\ndef registeredWords : Array Nat := "+words[0]+"\ndef caseWord (i : Nat) := registeredWords[i]?.getD 0\nend E107.PackedDecision\n")
    rows=data["rows"]
    assert len({r["caseIndex"] for r in rows})==len(rows)
    candidates=[]
    for r in rows:
        i,w,p=r["caseIndex"],r["word"],r["pivot"]
        assert 0<=i<990 and exact[i]==w and 1<=p
        name=f"DecisionCase{i:03}"
        code="import PackedCaseWords\nnamespace E107.PackedDecision\nopen Fleet107 E107.PackedUnitCases\n"
        for bit in ("false","true"):
            refs=r[bit+"Parents"]
            assert refs and 9552 in refs and all(isinstance(n,int) and 0<=n<=9552 for n in refs)
            code+=f"private def {bit}Refs : List Nat := ["+",".join(map(str,refs))+"]\n"
            code+="set_option maxRecDepth 65536 in\nset_option maxHeartbeats 0 in\n"
            code+=f"private theorem {bit}Closes : branchResult {w} {p} {bit} {bit}Refs = empty := by decide +kernel\n"
        code+=f"theorem excludes_case_{i:03} (v : Nat → Bool) (base : ∀ n, n < 9538 → (baseAt n).Holds v)\n"
        code+=f"    (bits : ∀ j, j < 14 → v (unitIndex j) = (caseWord {i}).testBit j) : False := by\n"
        code+=f"  have word : caseWord {i} = {w} := by decide +kernel\n  rw [word] at bits\n"
        code+=f"  exact exclude_from_split {w} {p} falseRefs trueRefs falseCloses trueCloses v base bits\n"
        code+=f"#print axioms excludes_case_{i:03}\nend E107.PackedDecision\n"
        Path(name+".lean").write_text(code)
        candidates.append(name)
    result={"started_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"lean":subprocess.check_output(["lean","--version"],text=True).strip(),
            "packet_sha256":sha(args.packet.read_bytes()),"original_source_sha256":sha(raw),"cases":[r["caseIndex"] for r in rows],"modules":{}}
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in result["lean"]
    def save():
        path=Path("one-split-receipt.tmp")
        path.write_text(json.dumps(result,indent=2)+"\n")
        path.replace("one-split-receipt.json")
    result["modules"]["PackedCaseWords"]=check_module("PackedCaseWords")
    save()
    assert result["modules"]["PackedCaseWords"]["checks"][-1]["exit"]==0
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
        futures={pool.submit(check_module,c):c for c in candidates}
        for fut in concurrent.futures.as_completed(futures):
            result["modules"][futures[fut]]=fut.result()
            save()
    result["complete"]=all(len(m["checks"])==2 and m["checks"][-1]["exit"]==0 for m in result["modules"].values())
    save()
    return 0 if result["complete"] else 1

if __name__=="__main__":
    raise SystemExit(main())
