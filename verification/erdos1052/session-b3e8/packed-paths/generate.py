#!/usr/bin/env python3
"""Encode only the immutable original121 checkpoint values, never frontier work."""
import ast
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
IMPORT = 'import PackedPathB3e8\n'
OPEN = 'open E1052SessionB3e8.PackedPath\n\n'
NS = 'E1052Session9a73.Row841'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def binding(data):
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}


def pack(path):
    if path is None:
        return 0
    n = 1
    for opcode, index in reversed(path):
        require(opcode == 1 and type(index) is int and 0 <= index < 16, 'exact opcode1/four-bit child domain')
        n = 16*n + index
    return n


def unpack(n):
    if n == 0:
        return None
    path = []
    while n >= 16:
        path.append((1,n%16))
        n //= 16
    require(n == 1, 'canonical terminal sentinel')
    return path


def main():
    original = (HERE/'inputs/Row841Checkpoints.lean').read_bytes()
    require(binding(original)['git_blob'] == '049bd13293b9cd29fb4310c258c07a6c5ad9a99f', 'original checkpoint blob')
    source = original.decode()
    pattern = re.compile(r'^(def (path\d{3}) : Option E1052Session9a73.Path := )(.*)$',re.M)
    matches = list(pattern.finditer(source))
    require(len(matches) == 121 and [m[2] for m in matches] == [f'path{i:03}' for i in range(121)], 'all original path names/order')
    records, chunks = [], []
    end, pairs = 0, 0
    contract = '''import Row841PackedPathConstantsB3e8

/-!
# Exact original Row841 checkpoint identities

Each theorem repeats one original literal Option Path from the immutable
checkpoint source. These121 kernel computations concern path data only;
they neither reconstruct a frontier nor rerun or certify a Row841 segment.
-/

set_option autoImplicit false

namespace E1052SessionB3e8.PackedPathContract

'''
    for i, match in enumerate(matches):
        body = match[3]
        if body == 'none':
            path = None
        else:
            require(body.startswith('some ['), 'literal original Option Path')
            path = ast.literal_eval(body.removeprefix('some '))
            require(type(path) is list and all(type(t) is tuple and len(t)==2 for t in path), 'literal pair list')
            pairs += len(path)
        n = pack(path)
        require(unpack(n) == path, 'exact independent Python round trip')
        literal = str(n) if n < 2 else hex(n)
        changed = 'decode ' + literal
        chunks += [source[end:match.start(3)],changed]
        end = match.end(3)
        contract += (f'theorem row841_{match[2]}_exact :\n'
                     f'    E1052Session9a73.Row841.{match[2]} =\n'
                     f'      ({body} : Option (List (Nat × Nat))) := by decide +kernel\n\n')
        records.append({'name':match[2],'original_body':body,'encoded':literal,
                        'path_length':None if path is None else len(path),
                        'original_rhs_bytes':len(body.encode()),'encoded_rhs_bytes':len(changed.encode())})
    chunks.append(source[end:])
    transformed = ''.join(chunks)
    require(source.count('import lemmas.E1052Session9a73.Frontier\n') == 1, 'one original import')
    transformed = transformed.replace('import lemmas.E1052Session9a73.Frontier\n',
                                      'import lemmas.E1052Session9a73.Frontier\n'+IMPORT,1)
    transformed = transformed.replace('namespace '+NS+'\n\n','namespace '+NS+'\n\n'+OPEN,1)
    inverse = transformed.replace(IMPORT,'',1).replace(OPEN,'',1)
    for record in records:
        before = f"def {record['name']} : Option E1052Session9a73.Path := decode {record['encoded']}"
        after = f"def {record['name']} : Option E1052Session9a73.Path := {record['original_body']}"
        require(inverse.count(before) == 1, 'one inverse checkpoint')
        inverse = inverse.replace(before,after,1)
    require(inverse.encode() == original and pairs == 1548, 'exact original byte inverse and full pair count')
    require(records[0]['original_body'] == 'some []' and records[-1]['original_body'] == 'none', 'original optional endpoints retained')
    contract += 'end E1052SessionB3e8.PackedPathContract\n\n'
    contract += '#print axioms E1052SessionB3e8.PackedPath.decode\n'
    for record in records:
        contract += '#print axioms E1052SessionB3e8.PackedPathContract.row841_'+record['name']+'_exact\n'
    output = transformed.encode()
    inferred = transformed.replace(' : Option E1052Session9a73.Path := decode ', ' := decode ')
    require(len(re.findall(r'^def path\d{3} := decode ', inferred, re.M)) == 121, 'all121 inferred exact constants')
    constants = '''import PackedPathB3e8

/-!
# The original Row841 path constants in packed form

Only checkpoint values appear here. Their original declaration names and
order are retained. The original Path abbreviation is List (Nat × Nat),
which is exactly the inferred decoder result under Option.
-/

namespace E1052Session9a73.Row841

open E1052SessionB3e8.PackedPath

'''
    constants += '\n'.join(re.findall(r'^def path\d{3} := decode .*$', inferred, re.M))
    constants += '\n\nend E1052Session9a73.Row841\n'
    helper = (HERE/'PackedPathB3e8.lean').read_bytes()
    frontier = (HERE/'inputs/Frontier.lean').read_bytes()
    require(binding(frontier)['git_blob'] == 'abcd3b5449d3753f9397d489e11dfb6057868ea1', 'exact released Frontier helper')
    (HERE/'Row841PackedCheckpointsB3e8.lean').write_bytes(output)
    (HERE/'Row841PackedCheckpointsInferredB3e8.lean').write_bytes(inferred.encode())
    (HERE/'Row841PackedPathConstantsB3e8.lean').write_bytes(constants.encode())
    (HERE/'Row841PathIdentitiesB3e8.lean').write_bytes(contract.encode())
    helper_body = helper.decode().split('namespace E1052SessionB3e8.PackedPath\n\n',1)[1].split('\nend E1052SessionB3e8.PackedPath',1)[0]
    raw_saving = len(original)-len(output)
    report = {
        'schema':'e1052-row841-packed-path-source-transform-v1','session_id':'sess-20261214-0606-b3e8',
        'status':'FINITE_IDENTITY_SOURCES_PREPARED_LEAN_PENDING',
        'original':binding(original),'original_frontier':binding(frontier),'decoder':binding(helper),
        'transformed_checkpoints':binding(output),'literal_identity_contract':binding(contract.encode()),
        'transformed_checkpoints_inferred_exact_type':binding(inferred.encode()),
        'standalone121_actual_path_declarations':binding(constants.encode()),
        'original_path_definitions':121,'original_pairs':pairs,'original_opcodes':[1],'max_child_index':15,
        'max_path_length':max(r['path_length'] or 0 for r in records),
        'encoding':'0 denotes none; 1 denotes some[]; low hexadecimal digits decode first, each as opcode1 and that child index; leading1 sentinel preserves all zero digits.',
        'all_original_definitions_names_order_and_options_preserved':True,
        'all_original_bytes_restored_by_recorded_inverse':True,
        'only_source_edits':'Add one decoder import and namespace open; replace121 path RHS expressions.',
        'budget':{'original_checkpoint_bytes':len(original),'packed_checkpoint_bytes':len(output),
            'raw_checkpoint_saving_bytes':raw_saving,'decoder_full_module_bytes':len(helper),
            'decoder_definition_body_bytes':len(helper_body.encode()),
            'decoder_plus_packed_checkpoint_bytes':len(output)+len(helper),
            'net_saving_including_full_decoder_module_bytes':raw_saving-len(helper),
            'inferred_type_checkpoint_bytes':len(inferred.encode()),
            'decoder_plus_inferred_type_checkpoints_bytes':len(inferred.encode())+len(helper),
            'net_saving_with_exact_inferred_types_and_full_decoder_bytes':len(original)-len(inferred.encode())-len(helper),
            'released_Frontier_module_bytes':len(frontier),
            'frontier_plus_decoder_plus_checkpoint_bytes':len(frontier)+len(helper)+len(output),
            'identity_contract_bytes_not_submission_payload':len(contract.encode())},
        'paths':records,'frontier_computations_performed':0,'row_segments_rechecked':0,
        'whole_H3_proved':False,'stock_verdict':None,
        'larger_row_flattening_budget_pending_exact_segment_and_final_sources':True,
    }
    (HERE/'transform.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:report[k] for k in ['status','original_path_definitions','original_pairs','max_path_length','budget']},indent=2))


if __name__ == '__main__':
    main()
