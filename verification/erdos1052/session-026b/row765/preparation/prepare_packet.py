#!/usr/bin/env python3
"""Adapt only original row parameters in the accepted row764 proof controls."""
import ast, hashlib, io, json, re, subprocess, tokenize
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1];OLD=ROOT.parent/'row764';REPO=ROOT.parents[1]/'e1052-worktree'
BASE='d60f73e55b8658d59faf05d8b05e6329fb90c292'
CLAIM='51dc663efd59a08283aa81890889fff1f8e10d61'
OLD_CLAIM='733a8feb231069906739533002955426888c8450'
SOURCE='61fa3e91347285df3e135ed9ecc204f34b9a0f56'
SESSION='sess-20261214-0607-026b';SCOPE='h3_ordinary5749_row765_segmented_026b'
OLD_PREFIX='verification/erdos1052/session-026b/row764/'
FILES=[];CHANGES=[]
old_inventory=json.loads((OLD/'preparation/inventory.json').read_text())
old_bindings={x['path']:x for x in old_inventory['files']}

def binding(raw):return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}
def old(path):
    raw=(OLD/path).read_bytes();b=old_bindings[path]
    assert binding(raw)=={k:b[k]for k in ('bytes','sha256','git_blob')},path
    assert subprocess.check_output(['git','rev-parse',BASE+':'+OLD_PREFIX+path],cwd=REPO,text=True).strip()==b['git_blob'],path
    return raw
def write(path,raw):
    raw=raw.encode()if isinstance(raw,str)else raw;p=ROOT/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(raw)
    assert path not in FILES;FILES.append(path);return binding(raw)
def replace(s,a,b,required=True):
    n=s.count(a)
    if required:assert n,(a,b)
    if n:CHANGES.append({'old':a,'new':b,'occurrences':n})
    return s.replace(a,b)
def assignment(s,name,value):
    matches=[n for n in ast.parse(s).body if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id==name]
    assert len(matches)==1,name
    n=matches[0];lines=s.splitlines(keepends=True);lines[n.lineno-1:n.end_lineno]=[name+' = '+value+'\n'];CHANGES.append({'assignment':name,'new':value});return ''.join(lines)
def value(s,name):
    n=next(n for n in ast.parse(s).body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id==name)
    return ast.literal_eval(n.value)
def names(s):
    for a,b in [('ExpectedTypes764','ExpectedTypes765'),('Row764','Row765'),('row764','row765'),('ROW764','ROW765'),('row 764','row 765'),
      ('Ordinary14653','Ordinary5749'),('ordinary14653','ordinary5749'),('packed764','packed765'),('packet764','packet765'),('position440','position96')]:s=replace(s,a,b,False)
    return s
def python_numbers(s):
    # These are standalone Python identity/size literals, never substrings of
    # a certificate, hash or quoted Lean body. Count dictionaries are separate.
    mapping={'764':'765','14653':'5749','440':'96','1119':'1120','2251799813685248':'4398046511104'}
    tokens=[]
    for t in tokenize.generate_tokens(io.StringIO(s).readline):
        if t.type==tokenize.NUMBER and t.string in mapping:
            CHANGES.append({'numeric_token':t.string,'new':mapping[t.string],'line':t.start[0]});t=tokenize.TokenInfo(t.type,mapping[t.string],t.start,t.end,t.line)
        tokens.append(t)
    return tokenize.untokenize(tokens)
def counts(s):
    for a,b in [('Counter({0: 78, 1: 369, 8: 672})','Counter({0: 95, 1: 392, 8: 633})'),
      ('{"0": 78, "1": 369, "8": 672}','{"0": 95, "1": 392, "8": 633}')]:s=replace(s,a,b,False)
    return s

original=(ROOT/'selection/CellOrdinary5749.lean').read_bytes();original_b=binding(original)
assert original_b=={'bytes':1391,'sha256':'e389fc5d6332168fc68ea09f454d39533ba838ff2396f47d076d7e2b119a96c1','git_blob':'c4693d694827d92c8f1104c60363ea7e230ed233'}
words=re.findall(rb'0x[0-9a-f]+',original);assert len(words)==2 and words[0]==words[1];C=words[0].decode()
old_C=re.search(r'0x[0-9a-f]+',old('generation/GenerateRow764.lean').decode())[0]
word=int(C,16)>>7;digits=[]
while word:
    if word&1:digits.append(8);word>>=1
    else:digits.append(1 if word&2 else 0);word>>=2
action_counts={str(k):digits.count(k)for k in (0,1,8)}
assert len(digits)==1120 and action_counts=={'0':95,'1':392,'8':633} and int(C,16)%128==42
contract=(ROOT.parent/'review-765/ExpectedTypes765.lean').read_bytes();contract_b=binding(contract)
assert contract_b=={'bytes':2168,'sha256':'fd2614095340d75c76de42e4470aae14813a29a984016f32886daf743eae0dc3','git_blob':'39fec83915bef4f8b26c47b8db36662c776d90e3'}
preserved=['inputs/PureNumericDefault.lean','inputs/Composition.lean','inputs/Adapter.lean','harness/verify.py','harness/setup_runtime.py','harness/accepted-runtime-manifest.json','authentication/lean-module.cpp']
for path in preserved:write(path,old(path))
write('inputs/CellOrdinary5749.lean',original);write('review/ExpectedTypes765.lean',contract)

generator=names(old('generation/GenerateRow764.lean').decode())
for a,b in [(OLD_CLAIM,CLAIM),(old_C,C),('\\"row\\":764','\\"row\\":765'),('\\"w\\":14653','\\"w\\":5749'),('\\"position\\":440','\\"position\\":96'),
 ('cut != 2251799813685248','cut != 4398046511104'),('actionCount != 1119','actionCount != 1120'),('filter 14653 53 .ordinary','filter 5749 53 .ordinary')]:generator=replace(generator,a,b)
generator_b=write('generation/GenerateRow765.lean',generator)
emitter=counts(python_numbers(names(old('generation/generate_modules.py').decode())));emitter=assignment(emitter,'PACKED',repr(C))
for a,b in [('makeConfig 14653 53','makeConfig 5749 53'),('fastTable 14653 53','fastTable 5749 53'),('filter 14653 53','filter 5749 53'),
 ('ordinaryRows[440]? = some 14653','ordinaryRows[96]? = some 5749'),('ordinaryCells[440]?','ordinaryCells[96]?'),('test .ordinary 14653','test .ordinary 5749'),
 ('test_of_residual .ordinary 14653','test_of_residual .ordinary 5749'),('searchMode 14653 53','searchMode 5749 53')]:emitter=replace(emitter,a,b)
emitter_b=write('generation/generate_modules.py',emitter)

generate=counts(python_numbers(names(old('harness/generate.py').decode())))
generate=assignment(generate,'CLAIM',repr(CLAIM));generate=assignment(generate,'PACKED','int('+repr(C[2:])+', 16)')
pinned=[]
for src,dst,size,digest,blob in value(old('harness/generate.py').decode(),'PINNED'):
    src,dst=names(src),names(dst)
    b=original_b if 'CellOrdinary5749' in src else contract_b if 'ExpectedTypes765' in src else generator_b if 'GenerateRow765' in src else emitter_b if src.endswith('generate_modules.py') else {'bytes':size,'sha256':digest,'git_blob':blob}
    pinned.append((src,dst,b['bytes'],b['sha256'],b['git_blob']))
generate=assignment(generate,'PINNED',repr(pinned));generate_b=write('harness/generate.py',generate)
old_fixed=value(old('harness/build_manifest.py').decode(),'FIXED');fixed={names(k):v for k,v in old_fixed.items()}
fixed['ExpectedTypes765.lean']=contract_b;fixed['original/CellOrdinary5749.lean']=original_b
builder=counts(python_numbers(names(old('harness/build_manifest.py').decode())))
for name,x in [('CLAIM',repr(CLAIM)),('FIXED',repr(fixed)),('GENERATOR_CONTROL_SHA',repr(generate_b['sha256']))]:builder=assignment(builder,name,x)
for a,b in [('table index 440','table index 96'),('base 14653','base 5749'),('"cutoff_exponent": 51','"cutoff_exponent": 42'),
 (old_fixed['original/CellOrdinary14653.lean']['git_blob'],original_b['git_blob']),(old_fixed['ExpectedTypes764.lean']['git_blob'],contract_b['git_blob'])]:builder=replace(builder,a,b)
builder_b=write('harness/build_manifest.py',builder)
publisher=python_numbers(names(old('harness/publish_owned.py').decode()))
publisher=assignment(publisher,'CLAIM_COMMIT',repr(CLAIM));publisher=assignment(publisher,'GENERATOR_CONTROL_SHA',repr(generate_b['sha256']))
for a,b in [('row[ _-]?764','row[ _-]?765'),('packet[ _-]?764','packet[ _-]?765'),('(?:row|packet)[ _-]?764','(?:row|packet)[ _-]?765'),('(?<![0-9])14653(?![0-9])','(?<![0-9])5749(?![0-9])')]:publisher=replace(publisher,a,b)
publisher_b=write('harness/publish_owned.py',publisher)
workflow=names(old('harness/prepared-workflow.yml').decode());workflow_b=write('harness/prepared-workflow.yml',workflow)
reader=counts(python_numbers(names(old('authentication/authenticate.py').decode())))
for name,x in [('CLAIM',repr(CLAIM)),('FIXED',repr(fixed)),('PACKED_WORD','int('+repr(C)+', 16)'),('BUILDER',repr(builder_b['sha256'])),('ORCHESTRATOR',repr(generate_b['sha256'])),
 ('WORKFLOW',repr(workflow_b['sha256'])),('PUBLISHER',repr(publisher_b['sha256'])),('GENERATOR_SHA256',repr(generator_b['sha256'])),('EMITTER_SHA256',repr(emitter_b['sha256']))]:reader=assignment(reader,name,x)
for a,b in [('table index 440','table index 96'),('base 14653','base 5749'),('ordinaryRows[440]? = some 14653','ordinaryRows[96]? = some 5749'),('ordinaryCells[440]?','ordinaryCells[96]?'),
 ('Mode.ordinary 14653','Mode.ordinary 5749'),('searchMode 14653 53','searchMode 5749 53'),('data["cutoff"] == 2 ** 51 and PACKED_WORD % 128 == 51','data["cutoff"] == 2 ** 42 and PACKED_WORD % 128 == 42')]:reader=replace(reader,a,b)
reader_b=write('authentication/authenticate.py',reader)

ib=json.loads(old('generation/input-binding.json'))
ib.update(schema='e1052-row765-generation-inputs-v1',claim_commit=CLAIM,claim_scope=SCOPE,accepted_control_baseline_commit=BASE,
 original={'commit':SOURCE,'path':'lemmas/E1052H3Ced9/remaining/CellOrdinary5749.lean',**original_b,'namespace':'E1052H3Ced9.Remaining.Ordinary5749'},
 exact_row={'packet_index':765,'mode':'ordinary','base':5749,'exponent':53,'table_index':96,'packed':C,'cutoff_exponent':42,'cutoff':str(2**42),
 'encoded_actions':1120,'action_counts':action_counts,'segment_fuel':32,'segments':None,'min_segments':35,'max_segments':64,'terminal_cursor':[[],0],'continue_after_zero_code':True},
 generator=generator_b,emitter=emitter_b,independent_contract=contract_b)
ib['historical_failure'].update(elapsed_seconds=60.787962,peak_rss_kib=5121004)
ib['credit']='Original Witeg/PureNumericDefault contributors, d425/324f/ced9/f2f3,7a76 full-cursor segmentation,df99 row718 bounded dynamic producer, and accepted026b row764 controls.'
write('generation/input-binding.json',json.dumps(ib,indent=2)+'\n')
readme=f'''# Exact original E1052 row765 packet\n\nSession `{SESSION}` owns `{SCOPE}`, claimed at `{CLAIM}`. This inert packet preserves original ordinary5749, table index96, search exponent53, cutoff2^42 and the complete original packed certificate. No generation, native proof or actual segment count has yet been observed.\n\nOriginal `{SOURCE}:lemmas/E1052H3Ced9/remaining/CellOrdinary5749.lean`:1391bytes, SHA256 `{original_b['sha256']}`. Its historical kernel excessive-memory failure after60.787962seconds under-M5000 is retained unchanged. The original position/accepted/closed triple has no added premises; all state, configuration and residual guards remain intact.\n\nAccepted row764 controls at `{BASE}` supply complete-cursor fuel32 segmentation. The original1120 encoded instructions have counts0:95,1:392,8:633.35 is only the minimum chunk count; the bounded producer continues every pending item after code0 until exactly([],0), failing closed beyond64 segments. ActualN is fixed by committed real cursors before the canonical proof gate.\n\nEvery transition uses decide +kernel on the complete original cursor and unchanged cached-adapter semantics. The original residual-composition lemmas connect the chain. ExpectedTypes765 independently repeats both full certificate literals and the exact original position/accepted/closed types.\n\nSeven dependency/verifier/runtime/serializer files are byte-identical to accepted controls. The genuine4.33.1 release, complete3811-entry runtime, strict synchronous one-thread-M3500 compiler, separate kernel replay and300second limits remain unchanged. Required standard axioms are limited to propext,Classical.choice,Quot.sound. For observedN the gate hasN+2 candidates,N+6 compiled source modules,N+7 objects/replays,N+23 named audits,2N+15 commands and3 literal contracts.\n\nThe prepared workflow remains inert until a separate reviewed activation of `.github/workflows/e1052-row765-026b.yml`. Immutable candidate publication precedes source binding and native checking. The publisher checks the exact current scope and claim ancestry, touches only owned paths, pulls--rebase before every nonforced push, and immediately fetches/readbacks. Failed prefixes remain failures. Full actual artifact/source/raw-stream authentication and independent review precede completion.\n\nPreserve original Witeg/PureNumericDefault,d425/324f/ced9/f2f3,7a76,df99 and026b credits. This finite row claims no H3 assembly, stock-checker, upstream submission, merge or leaderboard result.\n'''
write('README.md',readme)
for path in FILES:
    if path.endswith('.py'):compile((ROOT/path).read_text(),path,'exec')
rows=[{'path':path,**binding((ROOT/path).read_bytes())}for path in sorted(FILES)];assert len(rows)==18
inventory={'status':'LOCAL_INERT_PACKET_SYNTAX_PASSED_NATIVE_PENDING','session_id':SESSION,'baseline':BASE,'claim_commit':CLAIM,'row':765,
 'exact_row':ib['exact_row'],'expected_gate_formulas':ib['expected_gate_formulas'],'preserved_paths_byte_identical':preserved,'files':rows,'lean_executed':False}
(ROOT/'preparation/inventory.json').write_text(json.dumps(inventory,indent=2)+'\n')
(ROOT/'preparation/adaptation-log.json').write_text(json.dumps({'baseline':BASE,'changes':CHANGES},indent=2)+'\n')
print(json.dumps({'status':inventory['status'],'files':len(rows),'generator':generator_b,'emitter':emitter_b,'reader':reader_b,'contract':contract_b}))
