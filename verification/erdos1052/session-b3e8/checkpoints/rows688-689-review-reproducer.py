#!/usr/bin/env python3
"""Independent parameter-only package audit; no witness generation or Lean execution."""
import ast
import hashlib
import json
import re
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
PACKAGES = ROOT / 'h3-work/rows688-689-b3e8'
BASE = PACKAGES / 'baseline'
CLAIM = 'e6e24f1ecc1a2cadc252aa7443f4c73d58f896f2'
BASE_BLOBS = {
    'GenerateRow680.lean': '4d9c29ff2bcb8cc5d60eb2c67bf8526bdee2c93c',
    'Row680Contract.lean': 'd64ffb834e494002417349c2fb5ea1d46cbd4df1',
    'generate_modules.py': 'f077a3fbb727c38cfc0870f53580fb83d2f79108',
    'run.py': '514f56674b02f6b64549acbcc6bb5a21800a0c4b',
    'verify.py': 'c9f4217694fffe739d449530ba513a704cc8c6be',
    'pins.json': '221f664fed399125052cc4573ec4314a2c7d900a',
    'workflow.yml': '30c09ea8e687c7d6f135a1e14023da7aef04233f',
}
EXPECTED = {
    688: (24181, 824, 743, 51, 'cd527009024be10f410708341c478bf7d071e773',
          'a289769a799db3d60eed0b366052275f710a857d', {0:48,1:255,8:440}),
    689: (15737, 480, 778, 50, '357e250a86896af98e431ef0b7fdcd9142511007',
          '0e44197961f692af4de4978162b42b88eb4f1699', {0:38,1:233,8:507}),
}


def bind(data):
    return {'bytes':len(data), 'sha256':hashlib.sha256(data).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}


def require(test, message):
    if not test:
        raise RuntimeError(message)


def theorem_type(text, name):
    found = re.findall(r'\btheorem\s+' + name + r'\s*:\s*([\s\S]*?)\s*:=', text)
    require(len(found) == 1, 'one exact theorem ' + name)
    s = found[0].replace('WitegForest.Mode.ordinary', '.ordinary')
    for ns in ['WitegRejectedCover.', 'WitegNumericInstructions.', 'WitegForest.']:
        s = s.replace(ns, '')
    return re.sub(r'\s+', '', s)


def main():
    for filename, expected in BASE_BLOBS.items():
        require(bind((BASE/filename).read_bytes())['git_blob'] == expected, 'accepted baseline ' + filename)
    bp = json.loads((BASE/'pins.json').read_text())
    original_manifest = json.loads((ROOT/'h3-inputs/manifest.json').read_text())
    require(bind((ROOT/'h3-inputs/manifest.json').read_bytes())['git_blob'] ==
            '495b38b277d8e9a0689fa1be8b8db3977455877b', 'frozen original manifest')
    rows = []
    for packet, (base, index, action_count, exponent, source_blob, claim_blob, counts) in EXPECTED.items():
        directory = PACKAGES / ('row' + str(packet))
        p = json.loads((directory/'pins.json').read_text())
        claim = json.loads((directory/'claim.json').read_text())
        require(bind((directory/'claim.json').read_bytes())['git_blob'] == claim_blob, 'published exact claim')
        require(p['claim_commit'] == CLAIM, 'claim commit')
        expected_row = dict(original_manifest['rows'][packet], packet_index=packet)
        require(p['row'] == expected_row, 'all frozen manifest row fields')
        require((p['row']['base'],p['row']['original_index'],p['row']['mode']) == (base,index,'ordinary'), 'exact target')
        require((claim['packet_index'],claim['base'],claim['original_index'],claim['search_depth']) ==
                (packet,base,index,53), 'owned exact target')
        source_path = PACKAGES/'original'/('CellOrdinary'+str(base)+'.lean')
        original_source = source_path.read_text()
        sb = bind(source_path.read_bytes())
        require(sb['git_blob'] == source_blob and all(p['original_source'][k] == v for k,v in sb.items()), 'original source hashes')
        packed = int(p['row']['certificate'],16)
        require(packed % 128 == exponent and str(2**exponent) == claim['cut'], 'exact cutoff')
        digits = []
        word = packed >> 7
        while word:
            if word & 1:
                digits.append(8); word >>= 1
            else:
                digits.append(1 if word & 2 else 0); word >>= 2
        require(len(digits) == action_count == p['expected_encoded_actions'], 'exact instruction count')
        require({d:digits.count(d) for d in set(digits)} == counts, 'exact opcode multiplicities')
        unchanged = set(bp) - {'claim','claim_commit','scope','row','expected_encoded_actions','original_source'}
        require(set(p) == set(bp) and all(p[k] == bp[k] for k in unchanged), 'all non-row pins unchanged')

        # Derive the substitution independently from the frozen row and baseline.
        # First protect complete certificates/hashes; then rewrite explicit identifiers and numeric tokens.
        def adapt(s):
            for old,new in [(bp['row']['certificate'],p['row']['certificate']),
                            (bp['original_source']['sha256'],p['original_source']['sha256']),
                            (bp['claim_commit'],CLAIM),
                            ('Ordinary10337','Ordinary'+str(base)),
                            ('ordinary10337','ordinary'+str(base)),
                            ('position265','position'+str(index))]:
                s=s.replace(old,new)
            for prefix in ['Row','row','ROW','packed','packet']:
                s=s.replace(prefix+'680', prefix+str(packet))
            for old,new in [(680,packet),(10337,base),(265,index),(699,action_count),(9007199254740992,2**exponent)]:
                s=re.sub(r'\b'+str(old)+r'\b',str(new),s)
            return s

        file_bindings = []
        for name in ['GenerateRow680.lean','Row680Contract.lean','generate_modules.py','run.py','workflow.yml']:
            new_name = name.replace('680',str(packet))
            target = directory/new_name
            require(adapt((BASE/name).read_text()) == target.read_text(), 'only permitted parameter changes: '+new_name)
            if target.suffix == '.py':
                ast.parse(target.read_bytes())
            file_bindings.append({'file':new_name, **bind(target.read_bytes())})
        require((directory/'verify.py').read_bytes() == (BASE/'verify.py').read_bytes(), 'unchanged actual proof worker')
        ast.parse((directory/'verify.py').read_bytes())
        guard = (directory/f'Row{packet}Contract.lean').read_text()
        for name in ['position','accepted','closed']:
            require(theorem_type(original_source,name) == theorem_type(guard,name+'_exact'), 'original literal contract '+name)
        generator = (directory/f'GenerateRow{packet}.lean').read_text()
        emitter = (directory/'generate_modules.py').read_text()
        require('[(55, some ⟨2048, [31, 223, 607], Fraction.one⟩)]' in generator, 'all seed fields')
        require('if actionCount != '+str(action_count) in generator, 'generator actions')
        require('current.1.isEmpty && current.2 == 0' in generator, 'literal terminal cursor')
        require('filter '+str(base)+' 53 .ordinary' in generator, 'search depth53')
        require('assert cursors[-1] == [[], 0]' in emitter, 'emitter terminal cursor')
        require('assert cursors[0] == [[[55, {"lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]}]], code]' in emitter, 'emitter complete seed')
        workflow = yaml.load((directory/'workflow.yml').read_text(), Loader=yaml.BaseLoader)
        require(set(workflow['on']) == {'push'}, 'push-only workflow')
        require(workflow['permissions'] == {'contents':'read'}, 'read-only workflow')
        require(workflow['concurrency']['cancel-in-progress'] == 'false', 'no cancellation')
        require(workflow['on']['push']['branches'] == ['swarm/problem-Erdos1052.erdos_1052'], 'owned branch')
        rows.append({'packet':packet,'base':base,'original_index':index,'search_depth':53,
                     'cut_exponent':exponent,'cut':2**exponent,'encoded_actions':len(digits),
                     'opcode_counts':counts,'claim_blob':claim_blob,'source':sb,'reviewed_sources':file_bindings,
                     'all_acceptance_controls_identical_after_parameterization':True,
                     'verify_py_byte_identical':True,'original_literal_types_preserved':True})
    report={'schema':'e1052-row688-689-independent-source-review-v1','reviewer':'/root/audit_prs',
            'session_id':'sess-20261214-0606-b3e8','claim_commit':CLAIM,
            'status':'SOURCE_REVIEW_PASSED_ACTUAL_HOSTED_PROOF_PENDING',
            'row_computation_run':False,'Lean_commands_run':0,'ref_writes':0,'rows':rows}
    (HERE/'rows688-689-review.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':report['status'],'rows':[{'packet':r['packet'],'base':r['base'],
                     'search_depth':r['search_depth'],'cut_exponent':r['cut_exponent'],
                     'encoded_actions':r['encoded_actions']} for r in rows],'Lean_commands_run':0},indent=2))


if __name__ == '__main__':
    main()
