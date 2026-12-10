"""Extract exact local segment checks from the work-weighted candidate."""
from hashlib import sha256
from pathlib import Path
import json,re,sys
p=Path(sys.argv[1]); raw=(p/'SparseCandidate.lean').read_bytes(); assert sha256(raw).hexdigest()=='de252a90021ec87bac7c3c5e96824c966f51091979cd9d70b3fee5dae76fd5a5'
s=raw.decode(); ns='W402.LongestPath.Fixed.LocalCertificate.ForcedWire.Spanning21'; start=re.search(r'^private def in\d+ :',s,re.M).start(); fixed=s[:start]
cs=json.loads((p/'plan.json').read_text())['recommended_plan']['chunk_descriptors']; boards=json.loads((p/'boards.json').read_text())['node_to_board']
# Compare the worst descendant of the previous timed-out segment and the
# globally largest measured-work segment; neither is the old failed check.
choices={'SplitWorst':max((c for c in cs if 31483<=c['root'] and c['end']<=33365),key=lambda c:c['work']),'GlobalWorst':max(cs,key=lambda c:c['work'])}
assert [c['root'] for c in choices.values()]==[31484,33365]
expected={'SplitWorst':'d5f81ee519eafcb812c79275dbc6550b883586f048e8c22555034abeb90bbb93','GlobalWorst':'0bdbe3605e66bb5120085126039e4420f99b1c19f03886b862d93ba6ee86dcb1'}
receipt={}
for label,c in choices.items():
    i=c['root']; ins=re.search(r'^private def in'+str(i)+r' :.*$',s,re.M).group(0); outs=re.search(r'^private def out'+str(i)+r' :.*$',s,re.M).group(0); name='diagnostic'+label
    check=f'\ntheorem {name} : segmentCheck packet 21 {c["fuel"]} (board {boards[str(i)]}) {i} {c["offset"]} in{i} out{i} = true := by\n  decide +kernel\nend\nend {ns}\n#print axioms {ns}.{name}\n'
    data=(fixed+ins+'\n'+outs+'\n'+check).encode(); file=p/(label+'Diagnostic.lean');file.write_bytes(data); assert sha256(data).hexdigest()==expected[label], label
    receipt[label]={'root':i,'nodes':c['size'],'work':c['work'],'dfs':c['dfs'],'bytes':len(data),'sha256':sha256(data).hexdigest()}
(p/'diagnostic-sources.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt,indent=2))
