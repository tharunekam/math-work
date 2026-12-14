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
PACKAGES = ROOT / 'h3-work/rows706-708-b3e8'
BASE = PACKAGES / 'baseline'
CLAIM = 'd879b5e3fc4b4968a7e7a5468568ad4f408fdcca'
BASE_BLOBS = {
    'GenerateRow688.lean': '55aa6e40cd46653435f76c775832047f8e9dff93',
    'Row688Contract.lean': 'd81f92e955255a238f0d56e6996819bff89d163d',
    'generate_modules.py': '62292756a874e37aea86429ec996999db0d4d1be',
    'run.py': '56ef9e7d6174c2ffbc4ae6c768dec60e795c0c6e',
    'verify.py': 'c9f4217694fffe739d449530ba513a704cc8c6be',
    'pins.json': '6547103266052a0c7fe4ed165ed2440a35b96edd',
    'workflow.yml': 'd39fcb970fc7c4a14903fb34fe6c7446f3bb18a3',
}
EXPECTED = {
    706: (15569, 474, 838, 46, '2940a1f3f47ea19d28e09d0f7667743067c2703c',
          'd0edae646044a68d5d7e471d0ce6c87355228147', {0:48,1:252,8:538}),
    708: (15661, 479, 835, 49, 'dfc95fd9d27feab4659e55d821e636bca43fd32b',
          '5089d8ff2f87f24514a1f04e3fa72c2bbce3818d', {0:37,1:281,8:517}),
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
                            ('Ordinary24181','Ordinary'+str(base)),
                            ('ordinary24181','ordinary'+str(base)),
                            ('position824','position'+str(index))]:
                s=s.replace(old,new)
            for prefix in ['Row','row','ROW','packed','packet']:
                s=s.replace(prefix+'688', prefix+str(packet))
            for old,new in [(688,packet),(24181,base),(824,index),(743,action_count),(2251799813685248,2**exponent)]:
                s=re.sub(r'\b'+str(old)+r'\b',str(new),s)
            return s

        file_bindings = []
        for name in ['GenerateRow688.lean','Row688Contract.lean','generate_modules.py','run.py','workflow.yml']:
            new_name = name.replace('688',str(packet))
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
    report={'schema':'e1052-row706-708-independent-source-review-v1','reviewer':'/root/audit_prs',
            'session_id':'sess-20261214-0606-b3e8','claim_commit':CLAIM,
            'accepted_template_commit':'f0a84b3d8fea096dee0cf2342764e3ac6d3a69f5',
            'accepted_template_run':49238923067,
            'accepted_template_independent_actual_review_git_blob':'03a26635a651121964eef3febabbbf79f5ce90f9',
            'independently_fetched_originals_and_claim_blobs':True,
            'status':'SOURCE_REVIEW_PASSED_ACTUAL_HOSTED_PROOF_PENDING',
            'row_computation_run':False,'Lean_commands_run':0,'ref_writes':0,'rows':rows}
    (HERE/'rows706-708-review.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':report['status'],'rows':[{'packet':r['packet'],'base':r['base'],
                     'search_depth':r['search_depth'],'cut_exponent':r['cut_exponent'],
                     'encoded_actions':r['encoded_actions']} for r in rows],'Lean_commands_run':0},indent=2))


if __name__ == '__main__':
    main()
