"""Generate the full 39,903-node optimized certificate or a bounded subtree shard.

By default write the packed 96-node-obligation whole root and an auditable
checkpoint frontier. --index N materializes an individual recorded subtree
without storing duplicate 280-KiB common prefixes for every potential shard.
"""
from pathlib import Path
from types import SimpleNamespace
import argparse
import hashlib
import json
import re
import sys
from generate_linear_plan import LinearTree,state_literal
from generate_sibling_slices import emit_slices
from assemble_grouped_candidate import PACKED,encode

C=Path(__file__).resolve().parent
ROOT=C.parent
WORK=ROOT.parent

def digest(x):return hashlib.sha256(x).hexdigest()

def subtree_view(tree, i):
    stop=tree.tails[i]
    return SimpleNamespace(label='with281',code=tree.code[i:stop],digest=digest(tree.code[i:stop]),
      states={k-i:v for k,v in tree.states.items() if i<=k<stop},
      kids={k-i:[x-i for x in vs] for k,vs in tree.kids.items() if i<=k<stop},
      tails={k-i:v-i for k,v in tree.tails.items() if i<=k<stop})

def frontier(tree, cap):
    splits=[];parts=[]
    def visit(i):
        n=tree.tails[i]-i
        if n<=cap:
            parts.append({'index':i,'stop':tree.tails[i],'nodes':n,'head':tree.states[i][0][0],
              'root_state':tree.states[i],'ops_sha256':digest(tree.code[i:tree.tails[i]])})
        else:
            splits.append({'index':i,'children':tree.kids[i],'actual_head_sequence':[tree.states[k][0][0] for k in tree.kids[i]]})
            for k in tree.kids[i]:visit(k)
    visit(0)
    all_indices=set(v['index'] for v in splits)
    for p in parts:
        block=set(range(p['index'],p['stop']));assert all_indices.isdisjoint(block);all_indices.update(block)
    assert all_indices==set(range(len(tree.code)))
    return {'max_shard_nodes':cap,'split_count':len(splits),'subtree_count':len(parts),
      'sum_subtree_nodes':sum(p['nodes'] for p in parts),'split_nodes':splits,'subtrees':parts,
      'coverage':'Disjoint subtree intervals plus the enumerated split nodes equal all 39,903 recorded indices. These are research shards; assembly still requires checked child transitions and all frontier theorems.'}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--index',type=int,default=0);ap.add_argument('--limit',type=int,default=96);ap.add_argument('--shard-cap',type=int,default=4000);args=ap.parse_args();assert 1<=args.limit<=96
    template=WORK/'verifier-w20/combined-fast-child751';src=(template/'probe.lean').read_text();head,rest=src.split('namespace FleetCertificate.ForestChunks\n',1);header='namespace FleetCertificate.ForestChunks\n'+rest.split('private def a1 : State :=',1)[0]
    tree=LinearTree('with281');baseline=tree.digest;tree.code=(ROOT/'mathematics/cache-coarse-sum-plans/with281.ops').read_bytes();tree.digest=digest(tree.code)
    plan_manifest=json.loads((ROOT/'mathematics/cache-coarse-sum-plans/manifest.json').read_text());record=next(a for a in plan_manifest['programs'] if a['root']=='with281');assert len(tree.code)==39903 and record['ops_sha256']==tree.digest
    i=args.index;view=subtree_view(tree,i);assert i in tree.states
    if view.kids[0]:
        body,stats=emit_slices([view],args.limit,header,PACKED,encode,research=True)
        assert body.count('checkPlan L L B')==1;body=body.replace('checkPlan L L B','checkPlan L0 L1 B')
    else:
        assert len(view.code)==1
        op=view.code[0]
        # A true leaf (0/1) or an explicit zero-arity branch (2) uses the same
        # one-opcode plan, which checks exactly its indicated predicate/children.
        body=header+'\nprivate def b0 : State := with281Initial\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem b0safe : Every [b0] := block ['+str(op)+'] _ (by decide +kernel)\ntheorem with281_initial_absent : ¬ Counterexample b0 := b0safe _ List.mem_cons_self\n#print axioms with281_initial_absent\nend FleetCertificate.ForestChunks\n'
        stats={'groups':1,'splits':0,'maximum_forest':1,'grouping':[{'covered_nodes':1}]}
    export='with281_initial_absent' if i==0 else 'with281_node'+str(i)+'_absent'
    if i:
        body=body.replace('private def b0 : State := with281Initial','private def b0 : State := '+state_literal(tree.states[i])).replace('with281_initial_absent',export)
    source=(head+body+'\nend\n').encode();folder='combined-fast-with281-slices'+str(args.limit)+(('-node'+str(i)) if i else '');out=WORK/'verifier-w20'/folder;out.mkdir(exist_ok=True)
    (out/'probe.lean').write_bytes(source);request=json.loads((template/'probe_request.json').read_text());request.update(source_sha256=digest(source),timeout_seconds=1800,purpose=f'Kernel-check optimized with281 preorder [{i},{tree.tails[i]}) in sibling-slice groups of ≤{args.limit}; both additive and full leaf tags, truncated+threshold children. Research-only.',requested_helper_axiom_reports=['FleetCertificate.childrenCombinedFast_eq','FleetCertificate.SharedPrice.hotHybridPureLeaf_sound','FleetCertificate.ForestChunks.'+export]);(out/'probe_request.json').write_text(json.dumps(request,indent=2)+'\n')
    for name in ('driver.py','probe_driver.py','elan-init.sh'):(out/name).write_bytes((template/name).read_bytes())
    info={'status':'PREPARED_NOT_KERNEL_CHECKED','source_sha256':digest(source),'source_bytes':len(source),'within_512_KiB':len(source)<=512*1024,'group_limit':args.limit,'root':'with281','slice':[i,tree.tails[i]],'nodes':len(view.code),'root_state':tree.states[i],'base_opcode_sha256':baseline,'retagged_root_opcode_sha256':tree.digest,'slice_sha256':view.digest,'hybrid_leaves':view.code.count(0),'full_leaves':view.code.count(1),'branches':sum(x>=2 for x in view.code),'grouping':stats,'final_theorem':'FleetCertificate.ForestChunks.'+export,'serial_driver_sha256':digest((out/'probe_driver.py').read_bytes())}
    (out/'manifest.json').write_text(json.dumps(info,indent=2)+'\n')
    if i==0:
        fallback=frontier(tree,args.shard_cap);(out/'subtree-coverage.json').write_text(json.dumps(fallback,indent=2)+'\n');print('Fallback:',fallback['subtree_count'],'subtrees plus',fallback['split_count'],'explicit split nodes')
    print(json.dumps({'folder':str(out.relative_to(WORK)),**{k:info[k] for k in ('source_bytes','source_sha256','nodes','group_limit','hybrid_leaves','full_leaves','branches','within_512_KiB')},'groups':stats['groups'],'splits':stats['splits'],'max_group':stats['maximum_forest']}))

if __name__=='__main__':main()
