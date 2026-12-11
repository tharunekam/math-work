"""Combine the accepted direct-edge prefix with the independently replayed weighted
cache segmentation. The output is a candidate, not a verified theorem. All
certified segment checks, cache transport, and skeleton checks are retained.
Usage: python combine_direct_segments.py DIRECT_SOURCE WEIGHTED_DIR OUT_DIR
WEIGHTED_DIR contains the earlier Candidate.lean, plan.json and boards.json.
Inputs are the immutable artifacts of runs 48674941060 and 48570518741.
"""
from pathlib import Path
from hashlib import sha256
import re,json,sys
p=Path(sys.argv[2]); out=Path(sys.argv[3]); out.mkdir(parents=True,exist_ok=True)
def read(path,digest):
    raw=path.read_bytes(); assert sha256(raw).hexdigest()==digest,(path,sha256(raw).hexdigest()); return raw.decode('utf-8')
s=read(Path(sys.argv[1]),'1d600e927ff5ee944c706271837fb8741d38ea29b2eb5544c592b1aa1f09ca9d')
w=read(p/'Candidate.lean','264499b9515c340ec5512a1e8881cf30ca3d1fc4b6a9808ce6569b6dd7e1abc5')
ns='W402.LongestPath.Fixed.LocalCertificate.ForcedWire'
root_ns=ns+'.Spanning21'
original=s
board='structure PackedBoard where\n  size : Nat\n  edges : Nat\n  marks : Nat\n'
assert s.count(board)==1;s=s.replace(board,board+'  deriving DecidableEq\n',1)
a=w.index('theorem completedFrom');b=w.index('\nend '+ns,a);i=s.index('\nend '+ns,s.index('theorem completed (n depth'))
s=s[:i]+'\n'+w[a:b]+s[i:]
a=w.index('/-- All explicit cache entries');b=w.index('\nprivate def threeMarks',a);i=s.index('\nprivate def threeMarks');s=s[:i]+'\n'+w[a:b]+s[i:]
a=w.index('section\nset_option maxRecDepth 100000');b=w.index('\nend '+root_ns,a);block=w[a:b]
# Only rename generated declarations; no change to numerical data or term structure.
ids=re.findall(r'private (?:def|theorem) ((?:in|out|c|s)\d+)\b',block); assert len(ids)==len(set(ids))==470
def base36(x):
    digits='0123456789abcdefghijklmnopqrstuvwxyz';r=''
    while x:r=digits[x%36]+r;x//=36
    return r or '0'
mapping={x:'q'+base36(i) for i,x in enumerate(ids)}
assert len(set(mapping.values()))==len(ids)
for q in mapping.values():assert not re.search(r'\b'+q+r'\b',block)
renamed=re.sub(r'\b(?:in|out|c|s)\d+\b',lambda m:mapping.get(m[0],m[0]),block)
reverse={v:k for k,v in mapping.items()};assert re.sub(r'\bq[0-9a-z]+\b',lambda m:reverse.get(m[0],m[0]),renamed)==block
a=s.index('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem checked');b=s.index('\nend '+root_ns,a)
combined=s[:a]+renamed+s[b:]
assert combined.split('theorem OMA.solution',1)[1]==original.split('theorem OMA.solution',1)[1]
# All page and word definitions, hence the physical tape and coordinate words, stay identical.
marker='namespace '+root_ns
assert combined.split(marker,1)[1].split('section\nset_option',1)[0]==original.split(marker,1)[1].split('set_option maxRecDepth 100000 in',1)[0]
assert len(combined.encode())<=524288
reports={}
def write(name,content):
    raw=content.encode('utf-8'); (out/name).write_bytes(raw);reports[name]={'bytes':len(raw),'sha256':sha256(raw).hexdigest()}
write('DirectSegmentCandidate.lean',combined)
# Use precisely the previously timed-out segments for a controlled A/B comparison.
# No trusted assertions about the imported cache: segmentSound uses actual prior
# exclusions in the full file, while the diagnostic checks only local computation.
plan=json.loads((p/'plan.json').read_text(encoding='utf-8'))['recommended_plan']; boards=json.loads((p/'boards.json').read_text(encoding='utf-8'))['node_to_board']
assert sha256(json.dumps(plan,sort_keys=True,separators=(',',':')).encode()).hexdigest()=='da5275e78cb306cc1a77d5ac8043ceb735f197161a5efdaec4d49bd7465d7d8f'
cs=plan['chunk_descriptors'];assert len(cs)==152 and plan['references_replayed']==11969
choices={'First':cs[0], 'SplitWorst':max((c for c in cs if 31483<=c['root'] and c['end']<=33365),key=lambda c:c['work']), 'GlobalWorst':max(cs,key=lambda c:c['work'])}
assert [c['root'] for c in list(choices.values())[1:]]==[31484,33365]
start=re.search(r'^private def '+mapping[ids[0]]+r' :',combined,re.M).start();fixed=combined[:start]
comment='/- A spanning-path obstruction using a one-sided certified direct-edge chord-run endpoint sweep. -/'
assert fixed.count(comment)==1;fixed=fixed.replace(comment,comment.replace('/-','/-!',1),1)
for label,c in choices.items():
    i=c['root'];ins=mapping['in'+str(i)];outs=mapping['out'+str(i)];inp=re.search(r'^private def '+ins+r' :.*$',combined,re.M).group(0);outp=re.search(r'^private def '+outs+r' :.*$',combined,re.M).group(0);name='diagnostic'+label
    check=f'\ntheorem {name} : segmentCheck packet 21 {c["fuel"]} (board {boards[str(i)]}) {i} {c["offset"]} {ins} {outs} = true := by\n  decide +kernel\nend\nend {root_ns}\n#print axioms {root_ns}.{name}\n'
    fname=label+'DirectSegment.lean';write(fname,fixed+inp+'\n'+outp+'\n'+check);reports[fname].update(root=i,nodes=c['size'],baseline_work=c['work'])
# Independently test the combined prefix (the real proof helpers, not the large tape).
prefix=combined.split(marker,1)[0].replace(comment,comment.replace('/-','/-!',1),1)
audit='\n'+''.join('#print axioms '+x+'\n' for x in ['W402.EndpointMasks.jumpSweepAll_hit','W402.LongestPath.Diagram.boundedEdge_mem',ns+'.completedFrom',ns+'.segmentSound',ns+'.skeletonSound',ns+'.three_marks_check'])
write('DirectSegmentPrefix.lean',prefix+audit)
report={'scope':'Deterministic source integration and reversible renaming only; no new Lean acceptance','input_artifacts':[48674941060,48570518741],'chunks':152,'skeleton_nodes':plan['skeleton_nodes'],'reference_events':11969,'renamed_declarations':len(ids),'uncompressed_bytes':len((s[:a]+block+s[b:]).encode()),'files':reports,'exit_status':0}
(out/'generation.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8');print(json.dumps(report,indent=2))
