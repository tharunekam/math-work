#!/usr/bin/env python3
"""Exact provisional source-size accounting, with no acceptance inference."""
import hashlib
import json
import re
from pathlib import Path

HERE=Path(__file__).resolve().parent


def bind(data):
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}


def need(ok,message):
    if not ok:raise RuntimeError(message)


def main():
    tree=json.loads((HERE/'inputs/row841-tree.json').read_bytes())
    need(tree['sha']=='f618ac04225941cb3d7c8375b7378f9a0b391474' and not tree['truncated'],'exact complete provisional source tree')
    lookup={x['path']:x for x in tree['tree']}
    final=(HERE/'inputs/row841/Final.lean').read_bytes().decode()
    imports=re.findall(r'^import lemmas\.E1052Session9a73\.Row841\.(\w+)$',final,re.M)
    need(len(imports)==19 and len(set(imports))==19,'all exact direct Final imports')
    need(set(n for n in imports if n.startswith('Segment'))=={'Segment000','Segment060','Segment119'},'three standalone exceptions only')
    need(set(n for n in imports if n.startswith('Batch'))=={f'Batch{i:03}' for i in range(15)},'all fifteen batches')
    row_sources=[]
    for name in imports+['Final']:
        path=HERE/'inputs/Row841Checkpoints.lean' if name=='Checkpoints' else HERE/'inputs/row841'/(name+'.lean')
        data=path.read_bytes();spec=lookup[name+'.lean']
        need(bind(data)['git_blob']==spec['sha'] and len(data)==spec['size'],'source-tree byte binding '+name)
        row_sources.append({'module':name,'source':str(path),**bind(data)})
    proof_sources=[Path(s['source']).read_text() for s in row_sources if s['module'] not in {'Checkpoints','Final'}]
    checked=[int(n) for source in proof_sources for n in re.findall(r'^theorem checked(\d{3})',source,re.M)]
    transitions=[int(n) for source in proof_sources for n in re.findall(r'^theorem transition(\d{3})',source,re.M)]
    need(sorted(checked)==sorted(transitions)==list(range(120)),'exact once-only120 checked/transition definitions')
    used=[int(n) for n in re.findall(r':= transition(\d{3})',final)]
    need(used==list(range(120)),'Final uses all120 transitions in original order')
    helper_paths=[HERE/'inputs/Composition.lean',HERE/'inputs/Adapter.lean',HERE/'inputs/Frontier.lean',HERE/'PackedPathB3e8.lean']
    sources=[p.read_bytes() for p in helper_paths]
    sources += [(HERE/'Row841PackedCheckpointsInferredB3e8.lean').read_bytes()]
    sources += [Path(s['source']).read_bytes() for s in row_sources if s['module']!='Checkpoints']
    raw_sum=sum(map(len,sources))
    # Only module-import lines are removed. Every declaration, namespace,
    # proof body, option and existing attribution/comment remains unchanged.
    parts=[re.sub(rb'^import [^\n]*\n',b'',s,flags=re.M) for s in sources]
    fragment=b'\n'.join(parts)
    (HERE/'Row841PackedFlatteningFragmentB3e8.lean').write_bytes(fragment)
    prefix_bytes=465215
    report={'schema':'e1052-row841-packed-path-provisional-flattening-budget-v1',
        'session_id':'sess-20261214-0606-b3e8','status':'EXACT_SOURCE_SIZE_ONLY_FULL_ROW_GATE_NOT_RUN',
        'input_tree':'f618ac04225941cb3d7c8375b7378f9a0b391474',
        'actual_run_reference_not_yet_receipt_bound_by_this_review':49235246875,
        'canonical_row_acceptance_inferred_from_tree':False,
        'row_source_files':row_sources,'shared_helper_files':[{'file':str(p),**bind(p.read_bytes())} for p in helper_paths],
        'source_file_count':len(sources),'batch_count':15,'standalone_segments':[0,60,119],
        'checked_declarations_exactly_once':120,'transition_declarations_exactly_once':120,
        'Final_transition_order_exact':True,'original_actions':3837,'explicitly_encoded_actions':3833,
        'raw_row_sources_bytes':sum(s['bytes'] for s in row_sources),
        'packed_row_and_shared_helpers_before_import_removal_bytes':raw_sum,
        'removed_import_bytes':raw_sum-sum(map(len,parts)),
        'join_separator_bytes':len(sources)-1,'flattened_fragment':bind(fragment),
        'flattening_changes':'Only import lines removed; complete source file bodies concatenated. Existing module namespaces, proof bodies, options and credits retained. Checkpoints use the separately kernel-verified121 inferred-type path constants.',
        'pre_BPE_pruned_prefix_bytes':prefix_bytes,'sum_prefix_and_this_one_row_fragment_bytes':prefix_bytes+len(fragment),
        'limit_bytes':524288,'over_limit_bytes':max(0,prefix_bytes+len(fragment)-524288),
        'maximum_prefix_bytes_to_fit_this_fragment_alone':524288-len(fragment),
        'other921_row_proofs_and_final_H3_composition_included':False,
        'full_row_compiled_or_replayed':False,'whole_H3_proved':False,'stock_verdict':None,
        'remaining_size_opportunities':'Factoring common segment predicates, transition lemmas and repeated local options could further reduce source; those changes are not present here and need their own exact signature and full row compile/kernel checks.'}
    (HERE/'row841-budget.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:report[k] for k in ['status','source_file_count','raw_row_sources_bytes','flattened_fragment','sum_prefix_and_this_one_row_fragment_bytes','over_limit_bytes','maximum_prefix_bytes_to_fit_this_fragment_alone']},indent=2))


if __name__=='__main__':main()
