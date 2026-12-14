#!/usr/bin/env python3
"""Adapt the accepted dynamic row759 packet to the unchanged original row764."""
import ast, collections, hashlib, io, json, re, subprocess, tokenize
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OLD = ROOT.parent / 'row759'
REPO = ROOT.parents[1] / 'e1052-worktree'
BASE = '58afb8ec21e26b1a530adf06ebdc55708d997d3d'
CLAIM = '733a8feb231069906739533002955426888c8450'
OLD_CLAIM = '5a5a94d0e9a245b8a05fa69ace49060832fb2821'
SESSION = 'sess-20261214-0607-026b'
SCOPE = 'h3_ordinary14653_row764_segmented_026b'
PREFIX = 'verification/erdos1052/session-026b/row764/'
OLD_PREFIX = 'verification/erdos1052/session-026b/row759/'
SOURCE = '61fa3e91347285df3e135ed9ecc204f34b9a0f56'
FILES, CHANGES = [], []
inventory = json.loads((OLD/'preparation/inventory.json').read_text())
OLD_BINDINGS = {r['path']:r for r in inventory['files']}

def binding(raw):
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def old(path):
    raw=(OLD/path).read_bytes(); expected=OLD_BINDINGS[path]
    assert binding(raw)=={k:expected[k] for k in ('bytes','sha256','git_blob')}, path
    actual=subprocess.check_output(['git','rev-parse',BASE+':'+OLD_PREFIX+path],cwd=REPO,text=True).strip()
    assert actual==expected['git_blob'], path
    return raw

def write(path, raw):
    raw=raw.encode() if isinstance(raw,str) else raw
    p=ROOT/path; p.parent.mkdir(parents=True,exist_ok=True); p.write_bytes(raw)
    assert path not in FILES; FILES.append(path)
    return binding(raw)

def replace(s,a,b,required=True):
    n=s.count(a)
    if required: assert n,(a,b)
    if n: CHANGES.append({'old':a,'new':b,'occurrences':n})
    return s.replace(a,b)

def assignment(s,name,expression):
    matches=[n for n in ast.parse(s).body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id==name]
    assert len(matches)==1,name
    node=matches[0];lines=s.splitlines(keepends=True)
    CHANGES.append({'assignment':name,'old':ast.get_source_segment(s,node),'new':name+' = '+expression})
    lines[node.lineno-1:node.end_lineno]=[name+' = '+expression+'\n']
    return ''.join(lines)

def value(s,name):
    n=next(n for n in ast.parse(s).body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id==name)
    return ast.literal_eval(n.value)

def names(s):
    for a,b in [('ExpectedTypes759','ExpectedTypes764'),('Row759','Row764'),('row759','row764'),
                ('ROW759','ROW764'),('row 759','row 764'),('Ordinary8521','Ordinary14653'),
                ('ordinary8521','ordinary14653'),('packed759','packed764'),('packet759','packet764'),
                ('position197','position440')]:
        s=replace(s,a,b,False)
    return s

def python_numbers(s):
    mapping={'759':'764','8521':'14653','197':'440','1070':'1119','392':'369','600':'672',
             '9007199254740992':'2251799813685248'}
    tokens=[]
    for t in tokenize.generate_tokens(io.StringIO(s).readline):
        if t.type==tokenize.NUMBER and t.string in mapping:
            CHANGES.append({'numeric_token':t.string,'new':mapping[t.string],'line':t.start[0]})
            t=tokenize.TokenInfo(t.type,mapping[t.string],t.start,t.end,t.line)
        tokens.append(t)
    return tokenize.untokenize(tokens)

original=(ROOT/'selection/CellOrdinary14653.lean').read_bytes()
original_b=binding(original)
assert original_b=={'bytes':1378,'sha256':'21548a09dfd51e813528f7508fea0256240ce71b7087278d3e3738e892b02a35','git_blob':'7193c9368ea66861e579c984a71e0a813ddfd8ad'}
words=re.findall(rb'0x[0-9a-f]+',original);assert len(words)==2 and words[0]==words[1]
C=words[0].decode();old_C=re.search(r'0x[0-9a-f]+',old('generation/GenerateRow759.lean').decode())[0]
n=int(C,16)>>7; digits=[]
while n:
    if n&1:digits.append(8);n>>=1
    else:digits.append(1 if n&2 else 0);n>>=2
counts={str(k):digits.count(k) for k in (0,1,8)}
assert len(digits)==1119 and counts=={'0':78,'1':369,'8':672}
assert int(C,16)%128==51
cutoff=2**51
contract=(ROOT.parent/'review-764/ExpectedTypes764.lean').read_bytes()
contract_b=binding(contract)
assert contract.count(words[0])==2 and b'ExpectedTypes764' in contract

preserved=['inputs/PureNumericDefault.lean','inputs/Composition.lean','inputs/Adapter.lean',
 'harness/verify.py','harness/setup_runtime.py','harness/accepted-runtime-manifest.json',
 'authentication/lean-module.cpp']
for path in preserved:write(path,old(path))
write('inputs/CellOrdinary14653.lean',original)
write('review/ExpectedTypes764.lean',contract)

generator=names(old('generation/GenerateRow759.lean').decode())
for a,b in [(OLD_CLAIM,CLAIM),(old_C,C),('\\"row\\":759','\\"row\\":764'),
 ('\\"w\\":8521','\\"w\\":14653'),('\\"position\\":197','\\"position\\":440'),
 ('cut != 9007199254740992','cut != 2251799813685248'),('actionCount != 1070','actionCount != 1119'),
 ('filter 8521 53 .ordinary','filter 14653 53 .ordinary')]:generator=replace(generator,a,b)
generator_b=write('generation/GenerateRow764.lean',generator)

emitter=python_numbers(names(old('generation/generate_modules.py').decode()))
emitter=assignment(emitter,'PACKED',repr(C))
for a,b in [('34 <= segments <= 64','35 <= segments <= 64'),
 ('makeConfig 8521 53','makeConfig 14653 53'),('fastTable 8521 53','fastTable 14653 53'),
 ('filter 8521 53','filter 14653 53'),('ordinaryRows[197]? = some 8521','ordinaryRows[440]? = some 14653'),
 ('ordinaryCells[197]?','ordinaryCells[440]?'),('test .ordinary 8521','test .ordinary 14653'),
 ('test_of_residual .ordinary 8521','test_of_residual .ordinary 14653'),('searchMode 8521 53','searchMode 14653 53')]:emitter=replace(emitter,a,b)
emitter_b=write('generation/generate_modules.py',emitter)

generate=python_numbers(names(old('harness/generate.py').decode()))
generate=assignment(generate,'CLAIM',repr(CLAIM))
generate=assignment(generate,'PACKED','int('+repr(C[2:])+', 16)')
pinned=[]
for src,dst,size,sha,blob in value(old('harness/generate.py').decode(),'PINNED'):
    src,dst=names(src),names(dst)
    if 'CellOrdinary14653' in src:b=original_b
    elif 'ExpectedTypes764' in src:b=contract_b
    elif 'GenerateRow764' in src:b=generator_b
    elif src.endswith('generate_modules.py'):b=emitter_b
    else:b={'bytes':size,'sha256':sha,'git_blob':blob}
    pinned.append((src,dst,b['bytes'],b['sha256'],b['git_blob']))
generate=assignment(generate,'PINNED',repr(pinned))
generate=replace(generate,'34 <= segments <= 64','35 <= segments <= 64')
generate_b=write('harness/generate.py',generate)

old_fixed=value(old('harness/build_manifest.py').decode(),'FIXED')
fixed={names(k):v for k,v in old_fixed.items()}
fixed['ExpectedTypes764.lean']=contract_b
fixed['original/CellOrdinary14653.lean']=original_b
builder=python_numbers(names(old('harness/build_manifest.py').decode()))
builder=assignment(builder,'CLAIM',repr(CLAIM))
builder=assignment(builder,'FIXED',repr(fixed))
builder=assignment(builder,'GENERATOR_CONTROL_SHA',repr(generate_b['sha256']))
for a,b in [('table index 197','table index 440'),('base 8521','base 14653'),
 ('"cutoff_exponent": 53','"cutoff_exponent": 51'),
 (old_fixed['original/CellOrdinary8521.lean']['git_blob'],original_b['git_blob']),
 (old_fixed['ExpectedTypes759.lean']['git_blob'],contract_b['git_blob'])]:builder=replace(builder,a,b)
builder_b=write('harness/build_manifest.py',builder)

publisher=python_numbers(names(old('harness/publish_owned.py').decode()))
publisher=assignment(publisher,'CLAIM_COMMIT',repr(CLAIM))
publisher=assignment(publisher,'GENERATOR_CONTROL_SHA',repr(generate_b['sha256']))
for a,b in [('row[ _-]?759','row[ _-]?764'),('packet[ _-]?759','packet[ _-]?764'),
 ('(?:row|packet)[ _-]?759','(?:row|packet)[ _-]?764'),
 ('(?<![0-9])8521(?![0-9])','(?<![0-9])14653(?![0-9])')]:publisher=replace(publisher,a,b)
publisher_b=write('harness/publish_owned.py',publisher)
workflow=names(old('harness/prepared-workflow.yml').decode())
workflow_b=write('harness/prepared-workflow.yml',workflow)

reader=python_numbers(names(old('authentication/authenticate.py').decode()))
for name,x in [('CLAIM',repr(CLAIM)),('FIXED',repr(fixed)),('PACKED_WORD','int('+repr(C)+', 16)'),
 ('BUILDER',repr(builder_b['sha256'])),('ORCHESTRATOR',repr(generate_b['sha256'])),
 ('WORKFLOW',repr(workflow_b['sha256'])),('PUBLISHER',repr(publisher_b['sha256'])),
 ('GENERATOR_SHA256',repr(generator_b['sha256'])),('EMITTER_SHA256',repr(emitter_b['sha256']))]:reader=assignment(reader,name,x)
for a,b in [('table index 197','table index 440'),('base 8521','base 14653'),
 ('ordinaryRows[197]? = some 8521','ordinaryRows[440]? = some 14653'),('ordinaryCells[197]?','ordinaryCells[440]?'),
 ('Mode.ordinary 8521','Mode.ordinary 14653'),('searchMode 8521 53','searchMode 14653 53'),
 ('data["cutoff"] == 2 ** 53 and PACKED_WORD % 128 == 53','data["cutoff"] == 2 ** 51 and PACKED_WORD % 128 == 51'),
 ('34 <= segments <= 64','35 <= segments <= 64')]:reader=replace(reader,a,b)
reader_b=write('authentication/authenticate.py',reader)

input_binding=json.loads(old('generation/input-binding.json'))
input_binding.update(schema='e1052-row764-generation-inputs-v1',claim_commit=CLAIM,claim_scope=SCOPE,
 accepted_control_baseline_commit=BASE,original={'commit':SOURCE,'path':'lemmas/E1052H3Ced9/remaining/CellOrdinary14653.lean',**original_b,'namespace':'E1052H3Ced9.Remaining.Ordinary14653'},
 exact_row={'packet_index':764,'mode':'ordinary','base':14653,'exponent':53,'table_index':440,'packed':C,
 'cutoff_exponent':51,'cutoff':str(cutoff),'encoded_actions':1119,'action_counts':counts,
 'segment_fuel':32,'segments':None,'min_segments':35,'max_segments':64,'terminal_cursor':[[],0],'continue_after_zero_code':True},
 generator=generator_b,emitter=emitter_b,independent_contract=contract_b)
input_binding['historical_failure'].update(elapsed_seconds=66.79296,peak_rss_kib=5121076)
input_binding['credit']='Original Witeg/PureNumericDefault contributors, d425/324f/ced9/f2f3, 7a76 full-cursor segmentation, df99 row718 bounded dynamic producer, and accepted session026b row759 controls.'
write('generation/input-binding.json',json.dumps(input_binding,indent=2)+'\n')

readme=f'''# Exact original E1052 row764 packet\n\nSession `{SESSION}` owns only `{SCOPE}`, claimed at `{CLAIM}`. This is an inert preparation packet; generated witnesses and native proof results are still pending. It preserves the original ordinary base14653, table index440, search exponent53 and full packed certificate. The original cutoff is2^51, independently derived from the packed low seven bits.\n\n## Exact scope and method\n\nOriginal source `{SOURCE}:lemmas/E1052H3Ced9/remaining/CellOrdinary14653.lean` has1378bytes, SHA256 `{original_b['sha256']}`. The immutable175-failure record retains its actual kernel excessive memory consumption after66.79296seconds under-M5000. The original unchanged position/accepted/closed triple is required; no hypothesis, state, guard or certificate is changed.\n\nThe accepted row759 controls at `{BASE}` supply the bounded complete-cursor method. Fuel32 is fixed;1119 encoded instructions have counts0:78,1:369,8:672. The actual segment count N is unknown until the real generator reaches exactly([],0); it must continue pending work after code0. The producer fails closed above64 segments. Neither35 nominal chunks nor code0 alone is completion.\n\nEvery generated segment states the original cached transition on its entire ordered cursor and is proved with `decide +kernel`; the original f2f3 residual and cached-adapter lemmas compose those transitions. The independent ExpectedTypes764 module repeats the full literal original position/accepted/closed types. The frozen verifier is byte-identical to the accepted7a76 verifier.\n\n## Gates and publication\n\nThe prepared workflow is inert until copied separately to `.github/workflows/e1052-row764-026b.yml`. It authenticates the complete official4.33.1 archive and exact3811-entry Init runtime, generates untrusted cursors, publishes immutable candidates, binds the observed N and all source bytes, then runs strict synchronous single-thread Lean with-M3500 and separate kernel replay. Compiler and kernel commands each have300second ceilings. Named axioms are restricted to propext, Classical.choice and Quot.sound.\n\nFor observed N, there are N+2 candidate modules, N+6 compiled source modules, N+7 total native objects/replays, N+23 named axiom reports and2N+15 canonical commands. Three literal original contracts are mandatory. No actual N or proof success is claimed by this preparation.\n\nThe publisher rechecks the exact current claim and ancestry, touches only this row's owned paths, pulls--rebase before every nonforced push and immediately fetches/readbacks. Complete failed prefixes remain evidence and never become success. The independent reader executes no archive code or Lean and binds original raw streams, API identities, published source bytes, all native headers and standard-only audits. Only actual source-bound success plus independent review can release this finite row. WholeH3 assembly, stock checking, upstream publication and leaderboard results remain separate.\n\n## Provenance\n\nRetain original Witeg/PureNumericDefault credits, d425/324f/ced9/f2f3, session7a76 full-cursor segmentation, df99 bounded dynamic producer and accepted session026b row759 controls. Seven preserved runtime/dependency/serializer/verifier files remain byte-identical.\n'''
write('README.md',readme)

syntax=[]
for path in FILES:
    if path.endswith('.py'):compile((ROOT/path).read_text(),path,'exec');syntax.append(path)
rows=[{'path':p,**binding((ROOT/p).read_bytes())}for p in sorted(FILES)]
assert len(rows)==18
out={'status':'LOCAL_INERT_PACKET_SYNTAX_PASSED_NATIVE_PENDING','session_id':SESSION,'baseline':BASE,'claim_commit':CLAIM,'row':764,
 'exact_row':input_binding['exact_row'],'expected_gate_formulas':input_binding['expected_gate_formulas'],
 'python_syntax_checked':syntax,'lean_executed':False,'preserved_paths_byte_identical':preserved,'files':rows}
(ROOT/'preparation/inventory.json').write_text(json.dumps(out,indent=2)+'\n')
(ROOT/'preparation/adaptation-log.json').write_text(json.dumps({'baseline':BASE,'changes':CHANGES},indent=2)+'\n')
print(json.dumps({'status':out['status'],'files':len(rows),'generator':generator_b,'emitter':emitter_b,'reader':reader_b,'contract':contract_b}))
