"""Extract the new helper-only audit and two independently timed segment checks."""
from hashlib import sha256
from pathlib import Path
import json,re,sys
root=Path(sys.argv[1]); raw=(root/'SegmentedCandidate.lean').read_bytes(); assert len(raw)==505107 and sha256(raw).hexdigest()=='bbf6c3b2cf05ff6a8b856ed572087727223c39b0dd3982f436116deae791d6fd'
s=raw.decode(); namespace='W402.LongestPath.Fixed.LocalCertificate.ForcedWire'; marker='namespace '+namespace+'.Spanning21'; pre=s[:s.index(marker)]; assert s.count(marker)==1
names=['packedUpperRow_eq','completedFrom','segmentSound','skeletonSound','three_marks_check']
(root/'PrefixDiagnostic.lean').write_bytes((pre+'\n'.join('#print axioms '+namespace+'.'+n for n in names)+'\n').encode())
start=re.search(r'^private def in\d+ :',s,re.M).start(); fixed=s[:start]; data=json.loads((root/'segmentation.json').read_text())['recommended_plan']['chunk_descriptors']; boards=json.loads((root/'checkpoint-pages.json').read_text())['node_to_board']
for label,c in [('First',data[0]),('Largest',max(data,key=lambda x:x['size']))]:
    i=c['root']; ins=re.search(r'^private def in'+str(i)+r' :.*$',s,re.M).group(0); outs=re.search(r'^private def out'+str(i)+r' :.*$',s,re.M).group(0)
    theorem=f'diagnostic{label}'
    check=f'''\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem {theorem} : segmentCheck packet 21 {c['fuel']} (board {boards[str(i)]}) {i} {c['offset']} in{i} out{i} = true := by\n  decide +kernel\nend {namespace}.Spanning21\n#print axioms {namespace}.Spanning21.{theorem}\n'''
    (root/f'{label}Diagnostic.lean').write_bytes((fixed+ins+'\n'+outs+'\n'+check).encode())
print(json.dumps({f.name:{'bytes':f.stat().st_size,'sha256':sha256(f.read_bytes()).hexdigest()} for f in root.glob('*Diagnostic.lean')},indent=2))
