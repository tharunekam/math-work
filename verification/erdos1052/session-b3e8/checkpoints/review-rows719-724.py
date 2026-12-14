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
PACKAGES = ROOT / 'h3-work/rows719-724-b3e8'
BASE = PACKAGES / 'baseline'
CLAIM = '64d4f91e171d6466d8e327e7edc40467a29857ee'
BASE_BLOBS = {
    'GenerateRow706.lean': '7a5209633c36c0dfc7ecbf1e88d0a63214d1a4b4',
    'Row706Contract.lean': 'ede71f0c5fe4f07f0bcf5ad26feee90c8ba47136',
    'generate_modules.py': 'eef7898864f95ee79ba027d25547a0f524acc45a',
    'run.py': 'c34666ec69dff7cfb626dbe6a72ae49476e6eeeb',
    'verify.py': 'c9f4217694fffe739d449530ba513a704cc8c6be',
    'pins.json': '6ce0b790f82df1bcff6fec10b7a0cbd8ef8d4667',
    'workflow.yml': '5877b3883c5cc5fa707312fa5a0a7ff7ea306f14',
}
EXPECTED = {
    719: (7717, 171, 886, 53, '0603e2574ca9904edb5d67bd767f6daf714f69a9',
          'b10ae1413d38d40b3919d164e5e070d6fb51fe62', {0:112,1:195,8:579}),
    724: (18133, 570, 881, 53, '1e62aa14f75892c27284b24230d524396f9cea76',
          '1cf8ac92b6818dbb6a7ac809fa56cc4d795cdd9e', {0:57,1:284,8:540}),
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
        require(claim['session_id'] == 'sess-20261214-0606-b3e8' and claim['status'] == 'CLAIMED', 'session claim')
        require(claim['original_certificate'] == p['row']['certificate'] and claim['original_source_git_blob'] == source_blob, 'claimed original certificate/source')
        require(claim['ownership_paths'] == [f'lemmas/E1052SessionB3e8/Row{packet}/', f'verification/erdos1052/session-b3e8/row{packet}/', f'.github/workflows/e1052-row{packet}-b3e8.yml'], 'exact owned paths')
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
                            ('Ordinary15569','Ordinary'+str(base)),
                            ('ordinary15569','ordinary'+str(base)),
                            ('position474','position'+str(index))]:
                s=s.replace(old,new)
            for prefix in ['Row','row','ROW','packed','packet']:
                s=s.replace(prefix+'706', prefix+str(packet))
            for old,new in [(706,packet),(15569,base),(474,index),(838,action_count),(70368744177664,2**exponent)]:
                s=re.sub(r'\b'+str(old)+r'\b',str(new),s)
            return s

        file_bindings = []
        for name in ['GenerateRow706.lean','Row706Contract.lean','generate_modules.py','run.py','workflow.yml']:
            new_name = name.replace('706',str(packet))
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
    report={'schema':'e1052-row719-724-independent-source-review-v1','reviewer':'/root/audit_prs',
            'session_id':'sess-20261214-0606-b3e8','claim_commit':CLAIM,
            'accepted_template_commit':'77ea723ef5d737cd4e48dcd518d3c2649f85d307',
            'accepted_template_run':49243525594,
            'accepted_template_independent_actual_review_git_blob':'fc48005447e6950ac0cd1f980e131dc2976b2154',
            'independently_fetched_originals_and_claim_blobs':True,
            'status':'SOURCE_REVIEW_PASSED_ACTUAL_HOSTED_PROOF_PENDING',
            'row_computation_run':False,'Lean_commands_run':0,'ref_writes':0,'rows':rows}
    (HERE/'rows719-724-review.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':report['status'],'rows':[{'packet':r['packet'],'base':r['base'],
                     'search_depth':r['search_depth'],'cut_exponent':r['cut_exponent'],
                     'encoded_actions':r['encoded_actions']} for r in rows],'Lean_commands_run':0},indent=2))


if __name__ == '__main__':
    main()
