#!/usr/bin/env python3
"""Independent bounded acceptance checks for the node5 bulk prototype.
This does not execute Lean or change any repository reference.
"""
from pathlib import Path
import argparse
import copy
import hashlib
import importlib.util
import json
import subprocess
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--repository",type=Path,default=HERE.parents[4])
parser.add_argument("--fixture",type=Path,default=HERE/"fixtures/node5-v3")
args = parser.parse_args()
REPO = args.repository.resolve()
BASE = args.fixture.resolve()


def module(path, name):
    spec = importlib.util.spec_from_file_location(name,path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


g = module(HERE/"generate_bulk.py","bulk_candidate")
e = g.load_pinned(REPO,g.EMITTER,g.EMITTER_SHA,"reviewed_encoder_test")
v = g.load_pinned(REPO,g.VERIFIER,g.VERIFIER_SHA,"matrix_verifier_test")
cfg = g.decode((HERE/"node5-config.json").read_bytes())
seed,tree,evidence,_ = g.snapshot_input(REPO,cfg,v)
results = []


def reject(name, function):
    try:
        function()
    except (ValueError,AssertionError) as error:
        results.append({"check":name,"result":"rejected","reason":str(error)})
        return
    raise AssertionError("accepted forbidden input: "+name)


report = json.loads((BASE/"generation-receipt.json").read_text())
assert report["generator_sha256"] == hashlib.sha256((HERE/"generate_bulk.py").read_bytes()).hexdigest()
assert report["seed_path"] == v.encoded_path(seed) and len(seed) == 4
assert report["scope"] == "conditional_signed_seed_core" and not report["Lean_acceptance"]
assert report["replayed_subtree_totals"]["leaves"] == 2 and report["split_nodes"] == 1
assert evidence["snapshot_sha256"] == "975ab70aeaa813dde7b06c8dd3b1db1586820340d4c1bcc492e26dfef67f3c3e"
checked = []
v.check_tree(tree,v.base_rows()+list(seed),seed,checked)
assert v.totals(checked) == report["replayed_subtree_totals"]
results.append({"check":"actual_two_leaf_exact_replay","result":"passed","matrix_entries":392})

bad = dict(cfg,root_record="node-00001.json")
reject("open_snapshot_root",lambda:g.snapshot_input(REPO,bad,v))
bad_sha = dict(cfg,archive_sha256="0"*64)
reject("wrong_immutable_archive_digest",lambda:g.snapshot_input(REPO,bad_sha,v))
reject("duplicate_json_keys",lambda:g.decode('{"a":1,"a":2}'))
reject("path_traversal",lambda:g.path_text(g.PREFIX+"/../outside"))
reject("noncanonical_fraction",lambda:v.split_row([[1]+[0]*13,"2/4"]))
reject("float_normal_entry",lambda:v.split_row([[1.0]+[0]*13,"1/2"]))
reject("missing_child",lambda:v.check_tree(tree[:4],v.base_rows()+list(seed),seed,[]))
reject("leaf_limit",lambda:g.tree_shape(tree,seed,v,1))

packet={"domain":v.DOMAIN,"binding":v.BINDING,"alpha":"2/5","orientation":[[0,5]],
        "sources":v.SOURCE_HASHES,"seed_path":v.encoded_path(seed),"tree":tree}
reject("conditional_header_as_complete_packet",lambda:v.verify_packet(packet))
raw_leaf = copy.deepcopy(tree[3])
raw_leaf[1][1][0][2] = "0"
path = seed+(v.split_row([tree[1],tree[2]]),)
reject("zero_half_weight",lambda:e.encode_leaf(raw_leaf,e.base_rows()+list(path),e.adjacency()))

normal,beta=v.split_row([tree[1],tree[2]])
expr=g.append_expr("parent",(normal,beta),-1,e)
assert "(fun i => -((" in expr and expr.endswith(" (-20))")
assert g.append_expr("parent",((3,)+(0,)*13,g.Q(5,3)),1,e) ==        "(parent.append (tab [9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) 200)"
e.selfcheck()
results.append({"check":"non_grid_scaling_and_exact_negative_function","result":"passed"})

for record in report["generated_modules"]:
    raw=(BASE/"generated"/record["path"]).read_bytes()
    assert hashlib.sha256(raw).hexdigest()==record["sha256"] and len(raw)==record["bytes"]
for i in range(2):
    data=json.loads((BASE/f"integer-data/leaf-{i:04d}.json").read_text())
    assert data["original_rows"][:23] == [[list(a),str(b)] for a,b in e.base_rows()]
    assert data["original_rows"][23:27] == v.encoded_path(seed)
    assert all(x>=0 for row in data["integer_residual"] for x in row)
    assert data["matrix_entries_checked"]==196
results.append({"check":"generated_hashes_and_full_seed_rows","result":"passed"})

command=[sys.executable,str(HERE/"generate_bulk.py"),"--repository",str(REPO),
         "--config",str(HERE/"node5-config.json"),"--config-sha256",hashlib.sha256((HERE/"node5-config.json").read_bytes()).hexdigest(),
         "--stem","D2Node5","--output",str(BASE),"--max-leaves","2","--group-branches","2"]
run=subprocess.run(command,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=30)
assert run.returncode!=0 and b"new owned output directory required" in run.stderr
results.append({"check":"existing_output_is_not_overwritten","result":"rejected"})

summary={"status":"bounded_bulk_acceptance_checks_passed","generator_sha256":report["generator_sha256"],
         "config_sha256":report["config_sha256"],"checks":results,
         "Lean_execution":False,"full_D2_donor_proved":False}
(HERE/"prototype-checks.json").write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n")
print(json.dumps(summary,sort_keys=True))
