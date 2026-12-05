"""Check the explicit source, exhaustive split decisions, and all 33 original-F6 RUP exclusions."""
import hashlib, json, os, pathlib, sys
P=pathlib.Path(os.environ["F6_AUDIT"])
Q=pathlib.Path(os.environ["W117_RESIDUAL"])
sys.path.insert(0,str(Q))
from residual_rup import read_inputs, OriginalFormula, replay
data=json.loads((P/"projections.json").read_bytes())
raw=(Q/"frontier/signed-separation.json").read_bytes()
assert hashlib.sha256(raw).hexdigest()==data["base_sha256"]
frontier=json.loads(raw)["frontier"]
guard=frontier[6]["cube"]; assert guard==data["parent"] and frontier[6]["index"]==6
cl,ledger,_=read_inputs(Q/"inputs")
oracle=OriginalFormula(cl)
checked={r["path"]:r for r in data["projections"]};assert len(checked)==33
def check_ticket(name,delta):
    r=checked[name];assert r["split"]==delta
    need=r["at_least_one_red"];assert need and len(need)==len(set(need)) and all(v>0 for v in need)
    # Source hints number original units in parent-then-split order.
    full=guard+delta+[-v for v in need]
    replay(cl,full,[[[],r["original_rup_hints"]]])
    assert all(v in cl[r["original_blue_ap_row"]-1] for v in need)
def verify_tree(node,name,delta,d):
    if "leaf" in node:
        assert set(node)=={"leaf"} and node["leaf"]==name and d==5
        check_ticket(name,delta);return 1
    v=node["variable"];assert v>0 and v not in guard+delta and -v not in guard+delta
    result,_,mask=oracle.propagate(delta+guard,[])
    choices=[z for z in range(1,279) if mask&(1<<z)]
    assert result is None and v==choices[len(choices)//2]
    return verify_tree(node["when_true"],name+"T",[v]+delta,d+1)+verify_tree(node["when_false"],name+"F",[-v]+delta,d+1)
assert verify_tree(data["tree"],"r",[],0)==32;check_ticket("r",[])
eight=[262,249,230,166,191,204,205,170]
assert all(any(-v in k["cube"] for v in eight) for k in frontier+ledger)
print("Verified original formula, 53 frontier and 488 ledger eight-clause tests; 32 exact binary leaves plus 1 original parent; 33 source-bound all-blue exclusions from",sum(len(v["original_rup_hints"]) for v in data["projections"]),"RUP hints")
