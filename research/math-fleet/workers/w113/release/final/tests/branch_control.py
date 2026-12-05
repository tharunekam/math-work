"""Exercise refresh and exact tree ownership with two local Git remotes."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from publication import make_ready_branch, git, tree_entries, checkout_compatible, CHECKER_INPUTS, ANCESTORS, oid

def run():
 with tempfile.TemporaryDirectory() as temp:
    temp=Path(temp); a=temp/"canonical"; b=temp/"fork.git"; local=temp/"checkout"
    for x in (a,b,local): x.mkdir()
    env=dict(os.environ,GIT_CONFIG_NOSYSTEM="1",GIT_TERMINAL_PROMPT="0")
    git(a,"init","--quiet");git(b,"init","--bare","--quiet");git(local,"init","--quiet")
    for x in (a,local):
        git(x,"config","user.name","Release regression");git(x,"config","user.email","test@example.invalid")
    git(local,"remote","add","origin",str(a));git(local,"remote","add","submission",str(b))
    def write(f,s):
        p=a/f;p.parent.mkdir(exist_ok=True,parents=True);p.write_text(s)
    def record(msg):
        git(a,"add",".");git(a,"commit","--quiet","-m",msg)
        rev=git(a,"rev-parse","HEAD").stdout.decode().strip()
        git(local,"fetch","--quiet","origin",rev);return rev
    for path in (*CHECKER_INPUTS,*("reductions/"+q+".lean" for q in ANCESTORS)):write(path,"pinned")
    catalog={"meta":{"upstreamCommit":"pinned-formal"},"problems":[{"id":"Erdos128.erdos_128","decl":"Erdos128.erdos_128"}]}
    write("data/catalog.json",json.dumps(catalog))
    base=record("canonical")
    names={"proofs/Test.R1.H1.lean":b"theorem test : True := by trivial\n",
           "reductions/Test.R1.lean":b"theorem piece : True := by trivial\n"}
    branch="batch/regression"
    first,first_paths=make_ready_branch(local,env,base,branch,"control",names)
    assert set(first_paths)==set(names)
    again,_=make_ready_branch(local,env,base,branch,"control",names)
    assert again==first
    write("outside.txt","unrelated upstream work")
    catalog["problems"].append({"id":"Other"});write("data/catalog.json",json.dumps(catalog))
    next_base=record("unrelated")
    assert checkout_compatible(local,base,next_base,env)
    second,changed=make_ready_branch(local,env,next_base,branch,"control",names)
    assert first!=second and git(local,"merge-base","--is-ancestor",first,second).returncode==0
    assert git(local,"diff","--name-only",next_base,second).stdout.decode().splitlines()==sorted(names)
    assert tree_entries(local,second,names,env)=={t:oid(v) for t,v in names.items()}
    for t,d in names.items():write(t,d.decode())
    landed=record("upstream includes both original sources")
    assert make_ready_branch(local,env,landed,branch,"control",names)==(None,[])
    write(next(iter(names)),"different proof");conflict=record("other source")
    try:make_ready_branch(local,env,conflict,branch,"control",names)
    except RuntimeError as e: assert "already occupies" in str(e)
    else:raise AssertionError("changed target was silently overwritten")
    write(CHECKER_INPUTS[0],"incompatible checker");changed=record("new checker")
    assert not checkout_compatible(local,base,changed,env)
    print(json.dumps({"new_branch":True,"same_head_reused":True,"fast_forward_on_current_main":True,
      "exact_tree_delta":True,"unrelated_catalog_change_accepted":True,"already_landed_detected":True,
      "different_upstream_source_rejected":True,"incompatible_checker_rejected":True},indent=2))
if __name__=="__main__":run()
