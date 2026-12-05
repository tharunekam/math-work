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
from types import SimpleNamespace
from unittest.mock import patch

here=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("w68_audit",here/"audit.py")
audit=importlib.util.module_from_spec(spec);spec.loader.exec_module(audit)


def tree(entries):
    return b"".join(mode+b" "+name.encode()+b"\0"+bytes.fromhex(value)
                    for name,(mode,value) in sorted(entries.items()))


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
            return {k:(audit.root_dirs(objects[k]) if kind=="root" else scope.matches(kind,objects[k])) for k in group}
        def actual(owner,n,version,merged,scope):
            assert n in (2,4),"Inherited or absent statement triggered a REST lookup"
            files=({statement:{"status":"modified","object":k2}} if n==2 else {name:{"status":"added","object":k1}})
            return {"base":k1,"head":version,"hits":audit.changes(files,scope)}
        args=SimpleNamespace(input=folder/"input",output=out,source=source,minutes=1,diff_limit=4)
        # A refused raw tree must not discard good objects from the same fetch, or starve new work on retry.
        failed_db=audit.config(folder,"retry-fixture")
        pool={k1:(audit.UP,1),k2:(audit.UP,1)}
        with patch.object(audit,"fetch_trees",return_value={k2:{}}),contextlib.redirect_stdout(io.StringIO()):
            kept,fail=audit.scan(failed_db,None,"proofs",pool,scope,float("inf"))
        assert kept=={k2:{}} and fail[0]["count"]==1
        order=[]
        def recover(helper,owner,group,kind,scope):
            order.extend(group);return {k:{} for k in group}
        with patch.object(audit,"fetch_trees",side_effect=recover),contextlib.redirect_stdout(io.StringIO()):
            audit.scan(failed_db,None,"proofs",{**pool,k3:(audit.UP,1)},scope,float("inf"))
        assert order==[k3,k1] and failed_db.execute("SELECT count(*) FROM trees").fetchone()==(3,)
        failed_db.close()
        report={"merged_since":"cutoff","started":"start","finished":"end"}
        with patch.object(audit,"native",return_value=(report,rows,dict.fromkeys(roots))), \
             patch.object(audit,"prior",return_value=({}, {}, [])),patch.object(audit,"fetch_trees",side_effect=fixture), \
             patch.object(audit,"stable_diff",side_effect=actual) as remote,contextlib.redirect_stdout(io.StringIO()):
            audit.run(args);assert remote.call_count==2
            audit.run(args);assert remote.call_count==2,"Resuming repeated a confirmed changed-file lookup"
        summary=json.loads((out/"summary.json").read_text())
        assert summary["claim_clearance"] is False and summary["canonical_main"]==k3
        counts=summary["counts_by_observation"]
        assert counts[registered]["verified_changed_file"]==1
        assert counts[registered]["canonical_path_absent_history_ambiguous"]==1
        assert counts[prize]["verified_changed_file"]==1
        emitted=[json.loads(l)for l in gzip.open(out/"observations.jsonl.gz","rt")]
        assert not any(row["label"]==1 for row in emitted)
        assert next(row for row in emitted if row["label"]==3)["method"]=="unresolved"
    print("Passed inheritance, mutation, absence, rename, deletion, exact R163 scope, descendant exclusion and checkpoint replay.")
if __name__=="__main__":check(Path(sys.argv[1]).resolve())
