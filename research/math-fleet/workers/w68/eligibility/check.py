"""Offline regression checks against the pinned W67 directory parser."""
import contextlib
import gzip
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import sys
import tempfile
import threading
import zipfile
from types import SimpleNamespace
from unittest.mock import patch

here=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("w68_audit",here/"audit.py")
audit=importlib.util.module_from_spec(spec);spec.loader.exec_module(audit)


def tree(entries):
    return b"".join(mode+b" "+name.encode()+b"\0"+bytes.fromhex(value)
                    for name,(mode,value) in sorted(entries.items()))


def check_resume(folder):
    src=folder/"original";src.mkdir()
    key=json.dumps([1,audit.ZIP_SHA,"legacy-target-scope"])
    scope=object()
    # An unparsable tree between two valid objects cannot invalidate either verified sibling.
    raw=[b"",b"not-a-tree",tree({"proofs":(b"40000","ab"*20)})]
    objects={hashlib.sha1(b"tree "+str(len(v)).encode()+b"\0"+v).hexdigest():v for v in raw}
    helper=SimpleNamespace(git=lambda *a,**k:None, Reader=lambda _:contextlib.nullcontext(
        SimpleNamespace(get=lambda oid,kind:objects[oid])))
    valid,reason=audit.fetch_trees(helper,audit.UP,list(objects),"root",scope)
    assert len(valid)==2 and list(objects)[1] in reason
    items={f"{i:040x}":(audit.UP,1) for i in range(320)}
    db=audit.config(src,key)
    counter=threading.Barrier(2,timeout=10)
    workers=set()
    def partial(helper,owner,group,kind,scope):
        workers.add(threading.get_ident())
        counter.wait()
        # One independently missing tree in each of two simultaneous Git checkouts.
        return {oid:{} for oid in group[1:]}, "partial delivery"
    with patch.object(audit,"fetch_trees",side_effect=partial),contextlib.redirect_stdout(io.StringIO()):
        have,failed=audit.scan(db,None,"proofs",items,scope,float("inf"))
    assert len(workers)==2 and threading.get_ident() not in workers
    assert len(have)==318 and sorted(f["count"] for f in failed)==[1,1]
    missing=set(items)-set(have)
    with db:db.execute("INSERT INTO diffs VALUES (?,?,?,?)",("owner",1,"head","{}"))
    db.close()
    archive=folder/"57.zip"
    with zipfile.ZipFile(archive,"w",compression=zipfile.ZIP_DEFLATED) as z:z.write(src/"cache.sqlite","cache.sqlite")
    pin={"run_id":123,"attempt":1,"artifact_id":57,"sha256":audit.digest(archive)}
    meta={"id":57,"expired":False,"name":"w68-eligibility-123-1","workflow_run":{"id":123},"digest":"sha256:"+pin["sha256"]}
    out=folder/"resumed";out.mkdir()
    with patch.object(audit,"gh",return_value=meta),contextlib.redirect_stdout(io.StringIO()):
        for wrong_pin,wrong_key in ((pin,key+"wrong scope"),({**pin,"sha256":"0"*64},key)):
            try:audit.restore_cache(folder,out,wrong_pin,wrong_key)
            except ValueError:pass
            else:raise AssertionError("A mismatched cache or artifact pin was accepted")
            assert not (out/"cache.sqlite").exists()
        receipt=audit.restore_cache(folder,out,pin,key)
        assert receipt["verified_trees_restored"]=={"proofs":318}
        try:audit.restore_cache(folder,out,pin,key)
        except ValueError:pass
        else:raise AssertionError("An existing cache was overwritten")
    db=audit.config(out,key)
    def recover(helper,owner,group,kind,scope):
        assert set(group)==missing,"Refetched a tree certified by the predecessor run"
        return {oid:{} for oid in group},None
    with patch.object(audit,"fetch_trees",side_effect=recover) as fetch,contextlib.redirect_stdout(io.StringIO()):
        have,failed=audit.scan(db,None,"proofs",items,scope,float("inf"))
    assert len(have)==320 and not failed and fetch.call_count==1
    assert db.execute("SELECT count(*) FROM failures").fetchone()==(0,)
    assert db.execute("SELECT count(*) FROM diffs").fetchone()==(1,)
    with patch.object(audit,"fetch_trees",side_effect=RuntimeError("HTTP 429")), \
         patch.object(audit.time,"sleep") as backoff,contextlib.redirect_stdout(io.StringIO()):
        refused={f"{i:040x}":(audit.FORK,1) for i in range(1000,2000)}
        have,failed=audit.scan(db,None,"reductions",refused,scope,float("inf"))
        assert not have and sum(f["count"] for f in failed)==320
        backoff.assert_called_once()
    db.close()
    spec=folder/"pin.json";spec.write_text(json.dumps(pin))
    assert audit.select_pin(spec,456,1)==pin
    successor={"id":88,"digest":"sha256:"+"c"*64,"expired":False}
    with patch.object(audit,"gh",return_value={"total_count":1,"artifacts":[successor]}):
        assert audit.select_pin(spec,456,2)=={"run_id":456,"attempt":1,"artifact_id":88,"sha256":"c"*64}


def check(source):
    prior=source/"research/math-fleet/workers/w67/preflight"
    census=audit.module(prior/"parallel/census.py")
    targets=json.loads((here/"targets.json").read_text())["targets"]
    prize,registered,_,_=targets
    k1,k2,k3=["%040x"%v for v in (11,22,33)]
    # Git accepts both encodings. Open PR #190062 stores all three folders with an octal leading zero.
    padded=tree({d:(b"040000",v) for d,v in zip(audit.DIRS,(k1,k2,k3))})
    assert audit.root_dirs(padded)==dict(zip(audit.DIRS,(k1,k2,k3)))
    for mode in (b"100644",b"100755",b"120000",b"160000"):
        raw=tree({"proofs":(b"40000",k1),"reductions":(mode,k2),"statements":(b"40000",k3)})
        assert audit.root_dirs(raw)=={"proofs":k1,"reductions":None,"statements":k3}
        try:audit.root_dirs(raw+tree({"reductions":(b"40000",k1)}))
        except ValueError:pass
        else:raise AssertionError("Repeated filing entry was accepted")
    with tempfile.TemporaryDirectory() as temp:
        folder=Path(temp);out=folder/"result";cf=folder/"scope.json"
        check_resume(folder)
        cf.write_text(json.dumps({"schema":"w67-pr-path-cohort-v1","targets":targets,"canonical_commit":k1}))
        scope=census.Cohort(cf,audit.digest(cf));statement="statements/"+registered+".lean"
        orig={"mode":"100644","object":k1};modified={"mode":"100644","object":k2}
        assert audit.compare({statement:orig},{statement:orig})==({},[])
        assert audit.compare({statement:modified},{statement:orig})==({statement:modified},[])
        assert audit.compare({},{statement:orig})==({},[statement])
        name="reductions/"+prize+".R163.lean"
        raw=tree({name.split("/",1)[1]:(b"100644",k1),prize+".R1.H1.R2.lean":(b"100644",k2)})
        assert set(scope.matches("reductions",raw))=={name}
        assert not scope.target("proofs/"+prize+".R1.H1.lean")
        assert audit.changes({"other/x":{"status":"renamed","object":k2,"previous_filename":statement}},scope)[0]["path"]==statement
        assert audit.changes({statement:{"status":"removed","object":k1}},scope)[0]["status"]=="removed"
        assert audit.changes({statement:{"status":"unchanged","object":k1}},scope)==[]
        objects={}
        def put(data):
            sha=hashlib.sha1(b"tree "+str(len(data)).encode()+b"\0"+data).hexdigest()
            objects[sha]=data;return sha
        s1=put(tree({registered+".lean":(b"100644",k1)}))
        s2=put(tree({registered+".lean":(b"100644",k2)}))
        reduction=put(raw)
        roots=[put(tree({"statements":(b"40000",s)})) for s in (s1,s2)]
        roots.extend([put(tree({})),put(tree({"statements":(b"40000",s1),"reductions":(b"40000",reduction)}))])
        rows=[(audit.UP+"/final/main-control","refs/heads/main",k3,roots[0])]
        rows += [(audit.UP+"/open",i+1,"%040x"%(i+101),r) for i,r in enumerate(roots)]
        def fixture(helper,owner,group,kind,scope):
            return {k:(audit.root_dirs(objects[k]) if kind=="root" else scope.matches(kind,objects[k])) for k in group},None
        def actual(owner,n,version,merged,scope):
            assert n in (2,4),"Inherited or absent statement triggered a REST lookup"
            files=({statement:{"status":"modified","object":k2}} if n==2 else {name:{"status":"added","object":k1}})
            return {"base":k1,"head":version,"hits":audit.changes(files,scope)}
        args=SimpleNamespace(input=folder/"input",output=out,source=source,minutes=1,diff_limit=4)
        # A refused raw tree must not discard good objects from the same fetch, or starve new work on retry.
        failed_db=audit.config(folder,"retry-fixture")
        pool={k1:(audit.UP,1),k2:(audit.UP,1)}
        with patch.object(audit,"fetch_trees",return_value=({k2:{}},None)),contextlib.redirect_stdout(io.StringIO()):
            kept,fail=audit.scan(failed_db,None,"proofs",pool,scope,float("inf"))
        assert kept=={k2:{}} and fail[0]["count"]==1
        order=[]
        def recover(helper,owner,group,kind,scope):
            order.extend(group);return {k:{} for k in group},None
        with patch.object(audit,"fetch_trees",side_effect=recover),contextlib.redirect_stdout(io.StringIO()):
            audit.scan(failed_db,None,"proofs",{**pool,k3:(audit.UP,1)},scope,float("inf"))
        assert order==[k3,k1] and failed_db.execute("SELECT count(*) FROM trees").fetchone()==(3,)
        failed_db.close()
        report={"merged_since":"cutoff","started":"start","finished":"end"}
        with patch.object(audit,"native",return_value=(report,rows,dict.fromkeys(roots))), \
             patch.object(audit,"prior",return_value=({}, {}, [{"name":f"w67-pins-union-{audit.W67_RUN}-1"}])) as original,patch.object(audit,"fetch_trees",side_effect=fixture), \
             patch.object(audit,"stable_diff",side_effect=actual) as remote,contextlib.redirect_stdout(io.StringIO()):
            audit.run(args);assert remote.call_count==2
            audit.run(args);assert remote.call_count==2,"Resuming repeated a confirmed changed-file lookup"
        assert original.call_count==1,"Re-read the full W67 inventory archive after it was committed to this scope"
        summary=json.loads((out/"summary.json").read_text())
        assert summary["claim_clearance"] is False and summary["canonical_main"]==k3
        counts=summary["counts_by_observation"]
        assert counts[registered]["verified_changed_file"]==1
        assert counts[registered]["canonical_path_absent_history_ambiguous"]==1
        assert counts[prize]["verified_changed_file"]==1
        emitted=[json.loads(l)for l in gzip.open(out/"observations.jsonl.gz","rt")]
        assert not any(row["label"]==1 for row in emitted)
        assert next(row for row in emitted if row["label"]==3)["method"]=="unresolved"
    print("Passed inheritance, mutation, absence, rename, deletion, exact R163 scope, descendant exclusion and checkpoint replay. Cross-run artifact pins, scope mismatches, two parallel partial batches, cache continuity and service backoff passed.")
if __name__=="__main__":check(Path(sys.argv[1]).resolve())
