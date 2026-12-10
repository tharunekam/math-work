"""Extract exact local segment checks from the work-weighted candidate."""
from hashlib import sha256
from pathlib import Path
import json,re,sys
p=Path(sys.argv[1]); raw=(p/'Candidate.lean').read_bytes(); assert sha256(raw).hexdigest()=='264499b9515c340ec5512a1e8881cf30ca3d1fc4b6a9808ce6569b6dd7e1abc5'
s=raw.decode(); ns='W402.LongestPath.Fixed.LocalCertificate.ForcedWire.Spanning21'; start=re.search(r'^private def in\d+ :',s,re.M).start(); fixed=s[:start]
cs=json.loads((p/'plan.json').read_text())['recommended_plan']['chunk_descriptors']; boards=json.loads((p/'boards.json').read_text())['node_to_board']
# Compare the worst descendant of the previous timed-out segment and the
# globally largest measured-work segment; neither is the old failed check.
choices={'SplitWorst':max((c for c in cs if 31483<=c['root'] and c['end']<=33365),key=lambda c:c['work']),'GlobalWorst':max(cs,key=lambda c:c['work'])}
assert [c['root'] for c in choices.values()]==[31484,33365]
receipt={}
for label,c in choices.items():
    i=c['root']; ins=re.search(r'^private def in'+str(i)+r' :.*$',s,re.M).group(0); outs=re.search(r'^private def out'+str(i)+r' :.*$',s,re.M).group(0); name='diagnostic'+label
    check=f'\ntheorem {name} : segmentCheck packet 21 {c["fuel"]} (board {boards[str(i)]}) {i} {c["offset"]} in{i} out{i} = true := by\n  decide +kernel\nend\nend {ns}\n#print axioms {ns}.{name}\n'
    data=(fixed+ins+'\n'+outs+'\n'+check).encode(); file=p/(label+'Diagnostic.lean');file.write_bytes(data)
    receipt[label]={'root':i,'nodes':c['size'],'work':c['work'],'dfs':c['dfs'],'bytes':len(data),'sha256':sha256(data).hexdigest()}
(p/'diagnostic-sources.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt,indent=2))
