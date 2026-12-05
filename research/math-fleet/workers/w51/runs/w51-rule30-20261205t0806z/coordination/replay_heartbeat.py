"""Re-run the exact official planner on both immutable inputs to a W51 heartbeat."""
from pathlib import Path
from hashlib import sha1
import json
import subprocess
import sys
import tempfile

PIN="542477b7681c3b2c082689038e4fd6d59bc5a66b"
MODERN="research/agent-operations/CONTROL.json"
LEGACY="research/math-fleet/CONTROL.json"

def git(*args):
    return subprocess.check_output(["git",*args])

def oid(raw):
    return sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()

def file(commit,path,blob):
    data=git("show",commit+":"+path)
    assert oid(data)==blob==git("rev-parse",commit+":"+path).decode().strip()
    return data

def main():
    record=json.loads(Path(sys.argv[1]).read_bytes())
    assert record["status"]=="heartbeat" and record["planner_blob"]==PIN
    assert record["task"]=="lefttosolve:Rule30.centerColumn_not_eventually_periodic"
    assert record["run_id"]=="w51-rule30-20261205t0806z" and record["generation"]==5
    for commit in {record[k] for k in ("expected_head","legacy_head","main","commit")}|{record["checkpoint"]["commit"]}:
        git("fetch","--depth=1","--no-write-fetch-head","--filter=blob:none","origin",commit)
    git("rev-parse","--verify",record["commit"]+"^{commit}")
    assert git("cat-file","commit",record["commit"]).splitlines()[1]==("parent "+record["expected_head"]).encode()
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp)
        (d/"modern").write_bytes(file(record["expected_head"],MODERN,record["expected_blob"]))
        (d/"legacy").write_bytes(file(record["legacy_head"],LEGACY,record["legacy_blob"]))
        (d/"agent_claims.py").write_bytes(file(record["main"],"tools/agent_claims.py",PIN))
        file(record["checkpoint"]["commit"],record["checkpoint"]["path"],record["checkpoint_blob"])
        action={"op":"heartbeat","track":"lefttosolve","task":record["task"].split(":",1)[1],
                "run_id":record["run_id"],"generation":5,"now":record["now"],"checkpoint":record["checkpoint"]}
        (d/"action").write_text(json.dumps(action))
        cmd=[sys.executable,"-I",str(d/"agent_claims.py"),"--state",str(d/"modern"),"--action",str(d/"action"),
             "--head",record["expected_head"],"--blob",record["expected_blob"],"--legacy-state",str(d/"legacy"),
             "--legacy-head",record["legacy_head"],"--legacy-blob",record["legacy_blob"]]
        result=subprocess.run(cmd,capture_output=True,check=True)
        assert not result.stderr
        p=json.loads(result.stdout)
        original=file(record["commit"],MODERN,record["new_blob"])
        assert p["content"].encode()==original and p["new_blob"]==record["new_blob"]
        assert p["status"]=="heartbeat" and p["changed"] and p["revision"]==record["revision"]
        assert p["generation"]==5 and p["run_id"]==record["run_id"] and p["expires_at"]==record["expires_at"]
    print(json.dumps({"status":"official Python replay passed","exact_bytes":True,"planner_blob":PIN,
        "modern_parent":record["expected_head"],"legacy_head":record["legacy_head"],"commit":record["commit"],
        "new_blob":p["new_blob"],"expires_at":p["expires_at"],"revision":p["revision"]},sort_keys=True))


if __name__=="__main__":
    main()
