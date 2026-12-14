#!/usr/bin/env python3
"""Adversarial archive-root fixtures; no network, artifact execution, or Lean."""
import ast
import hashlib
import io
import json
from pathlib import Path
from pathlib import PurePosixPath
import stat
import warnings
import zipfile

HERE=Path(__file__).resolve().parent
source=(HERE/"authenticate_root_gate_v2.py").read_text()
tree=ast.parse(source)
selected=[n for n in tree.body if isinstance(n,ast.FunctionDef) and
          n.name in {"need","safe","zip_inventory","active_full_files","checked_full_index"}]
env=dict(PurePosixPath=PurePosixPath,stat=stat,REPORT={"checks":0})
exec(compile(ast.Module(body=selected,type_ignores=[]),"reviewed-selector-only","exec"),env)
active=["native-result/result.json","file-index.json","context/run.json"]
history="reviewed-controls/runs/49245550457/failure/native-result/result.json"
cases=[]


def fixture(label,names,accept,symlink=None,omit_index=None,duplicate_index=False):
    buffer=io.BytesIO()
    with warnings.catch_warnings():
        warnings.simplefilter("ignore",UserWarning)
        with zipfile.ZipFile(buffer,"w") as z:
            for name in names:
                info=zipfile.ZipInfo(name)
                if name==symlink:info.external_attr=(stat.S_IFLNK|0o777)<<16
                z.writestr(info,b"{}\n")
    try:
        with zipfile.ZipFile(io.BytesIO(buffer.getvalue())) as z:
            inventory,files=env["active_full_files"](z)
            assert set(inventory)==set(names) and set(files)==set(names)
            if history in names:assert history in files
            index=[{"path":name} for name in names if name!="file-index.json" and name!=omit_index]
            if duplicate_index:index.append(index[0])
            indexed=env["checked_full_index"](files,index)
            assert set(indexed)==set(names)-{"file-index.json"}
        passed=True;reason=None
    except ValueError as e:passed=False;reason=str(e)
    assert passed is accept,(label,passed,reason)
    cases.append(dict(case=label,expected_accept=accept,actual_accept=passed,
                      reason=reason,all_historical_members_retained=passed and history in names))


fixture("active and historical result context and index anchors",active+[history,
        "reviewed-controls/earlier/native-result/result.json",
        "reviewed-controls/earlier/context/run.json","reviewed-controls/earlier/file-index.json"],True)
fixture("only historical result cannot substitute for active",active[1:]+[history],False)
fixture("wrapped upload root cannot replace exact top-level",["other/"+x for x in active]+[history],False)
fixture("duplicate active root rejected",active+[active[0],history],False)
fixture("active result symlink rejected",active+[history],False,active[0])
fixture("historical symlink rejected rather than ignored",active+[history],False,history)
fixture("missing active context rejected",active[:2]+[history],False)
fixture("missing active index rejected",[active[0],active[2],history],False)
fixture("unsafe historical path rejected",active+[history,"../native-result/result.json"],False)
fixture("extra unindexed historical member rejected",active+[history],False,omit_index=history)
fixture("extra unindexed ordinary member rejected",active+["unexpected.bin"],False,omit_index="unexpected.bin")
fixture("duplicate index entry rejected",active+[history],False,duplicate_index=True)
output=HERE/"active-full-anchor-review-v2.json"
with output.open("x") as f:
    json.dump({"schema":"e107-v2-active-archive-anchor-fixtures-v1","cases":cases,
               "passed":len(cases),"lean_executed":False,"network_used":False,
               "reader_sha256":hashlib.sha256(source.encode()).hexdigest(),
               "test_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               "historical_index_verification_unchanged":True},f,indent=2,sort_keys=True)
    f.write("\n")
print(json.dumps({"passed":len(cases),"output":str(output)}))
