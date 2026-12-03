"""Check every grouped proof application against its expected original-tree position."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import re

from compare_grouped_tree import compare_data
from review_tree import parse

root = Path(__file__).resolve().parents[1] / 'implementation'
name = 'oeis-a113917.R1.H2.R1.H1.lean'
old = (root/'fallback'/name).read_text()
path = root/'grouped'/name
raw = path.read_bytes()
new = raw.decode()
expected_digest = '44759b08468ac94ac87dba2484e7fd0ddbff66b2cb50ec10e39909def28e0734'
assert sha256(raw).hexdigest() == expected_digest
assert sha256(old.encode()).hexdigest() == 'b2e1c0dd4f5af9b083850f8087953750636f216daca95e277826d0d8a05a65bc'
expected_import = 'import OMAReductions.R_oeis_a113917_R1_H2_R1'
assert re.findall(r'^import .*',new,re.M) == [expected_import]
assert new.split('namespace A113917BaseSix',1)[1].split('private def group0 :',1)[0] == old.split('namespace A113917BaseSix',1)[1].split('private def tree :',1)[0]
assert new.split('theorem closed :',1)[1] == old.split('theorem closed :',1)[1]
assert new.count('private def passes (x : ℕ) : Bool := (successors 6 x).all tree.contains') == 1
assert '(by decide +kernel) all_checked' in new.split('theorem closed :',1)[1]

declarations, shape, digest = compare_data(new, old)
assert {k for k in declarations if k.startswith('group')} == {f'group{i}' for i in range(4)}
expected_theorems={f'group{i}_checked':f'group{i}' for i in range(4)}|{'all_checked':'tree'}
actual_theorems={}
for key, term, body in re.findall(r'^private theorem (\w+) : (\w+)\.all passes = true :=\n  ([^\n]+)',new,re.M):
    assert expected_theorems[key] == term
    actual_theorems[key] = parse(body.replace('(by decide +kernel)', 'KERNEL'))
assert set(actual_theorems) == set(expected_theorems)
pivots=[]
parts=[]
group_calls=[]
def wire(data, proof):
    if isinstance(data, str):
        if re.fullmatch(r'part\d+',data):
            assert proof == 'KERNEL'
            parts.append(data)
            return
        assert data.startswith('group') and proof == data+'_checked'
        group_calls.append(data)
        wire(declarations[data],actual_theorems[proof])
        return
    node, value, left, right = data
    assert node == '.node' and isinstance(proof,list) and len(proof) == 4
    assert proof[:2] == ['LookupTree.node_all','KERNEL']
    pivots.append(int(value))
    wire(left,proof[2])
    wire(right,proof[3])
wire(declarations['tree'], actual_theorems['all_checked'])
assert parts == [f'part{i}' for i in range(256)]
assert len(pivots) == len(set(pivots)) == 255
assert group_calls == [f'group{i}' for i in range(4)]

suffix = new.split('private def group0 :',1)[1].split('theorem closed :',1)[0]
# Exact line grammar for new definitions and proofs. The long tree/proof terms
# have all been parsed above, so the delta cannot introduce extra commands.
command_lines=[l for l in suffix.splitlines() if l and not l[0].isspace()]
assert command_lines == (
 [f'private def group{i} : LookupTree :=' for i in range(1,4)] +
 ['private def tree : LookupTree :=','private def passes (x : ℕ) : Bool := (successors 6 x).all tree.contains'] +
 [line for i in range(4) for line in ['set_option maxRecDepth 4096 in','set_option maxHeartbeats 16000000 in',f'private theorem group{i}_checked : group{i}.all passes = true :=']] +
 ['private theorem all_checked : tree.all passes = true :='])
new_code = re.sub(r'/-![\s\S]*?-/', '', new)
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|macro|syntax|elab|initialize|run_cmd|partial|opaque)\b',new_code)
result={'sha256':expected_digest,'bytes':len(raw),'baseline_fallback_sha256':sha256(old.encode()).hexdigest(),
        'import_and_exact_final_theorem':True,'canonical_relation_and_inclusion_unchanged':True,
        'tree_data_and_branch_shape_equal_to_audited_fallback':True,'state_count_including_zero':34763,
        'canonical_positive_states_sha256':digest,'all_distinct_auxiliary_edges_including_zero_loop':126441,
        'groups_wired_in_order':group_calls,'subtree_checks_in_exact_left_to_right_order':len(parts),
        'unique_pivot_checks':len(pivots),'each_group_pivots':63,'top_pivots':3,
        'delta_options':{'maxRecDepth':4096,'maxHeartbeats':16000000,'scope':'each of four grouped theorem commands'},
        'status':'independent static audit passed; full exact-byte official checker gate pending'}
print(json.dumps(result,indent=2))
