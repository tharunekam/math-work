"""Compile the registered proof once and allow each offset to use a smaller authenticated dictionary."""
from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
out=root/'local-dictionary';out.mkdir(exist_ok=True)
old=(root/'registered-shards/Owner36RegisteredBlocks.lean').read_text()
text=old.replace('import Owner36InheritedAuthenticator','import Owner36CofactorOracle')
begin=text.index('private def projected (')
text=text[:begin]+'''class LookupSource where
  oracle : Owner36Mask.Oracle
  authentic : Owner36Mask.Authentic oracle

variable [lookupData : LookupSource]

'''+text[begin:]
text=text.replace('sparsePivots Owner36FullChecks.packedOracle Owner36FullChecks.allAuthentic',
                  'sparsePivots lookupData.oracle lookupData.authentic')
start=text.index('private theorem empty_of_sub')
text=text[:start]+'variable [lookupData : LookupSource]\n\n'+text[start:]
start=text.index('def checkBlock (')
text=text[:start]+'variable [lookupData : LookupSource]\n\n'+text[start:]
for theorem in ('empty_of_sub','expandUnder','span_append','finishSeed'):
    text=text.replace('private theorem '+theorem+' ', 'omit lookupData in\nprivate theorem '+theorem+' ')
for theorem in ('combineBlocks','seed_of'):
    text=text.replace('\ntheorem '+theorem+' ', '\nomit lookupData in\ntheorem '+theorem+' ')
assert 'Owner36FullChecks' not in text
core=out/'Owner36LookupBlocks.lean';core.write_text(text)
def restore_mask_proof(fragment):
    template=(root/'ConcreteOracle.fragment').read_text()
    start=template.index('      by_cases flag :')
    end=template.index('\ndef fieldGood',start)
    return fragment.replace('\ndef fieldGood', template[start:end]+'\ndef fieldGood',1)

localdata=restore_mask_proof((root/'SparsePilotDictionary.fragment').read_text())
data=out/'Owner36Local25Data.lean';data.write_text('import Owner36CofactorOracle\n\nnamespace Certificate25Offset0\n'+localdata+'\nend Certificate25Offset0\n')
num='0x639504873cf3cf23b2b'
sample=out/'Owner36Local25Result.lean'
sample.write_text(f'''import Owner36LookupBlocks
import Owner36Local25Data

namespace A325480Modular.AnchorCertificate
local instance : LookupSource :=
  ⟨Certificate25Offset0.Owner36FullChecks.packedOracle, Certificate25Offset0.Owner36FullChecks.allAuthentic⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem localOffset25 : Covered 25 0 1 :=
  block_of (code := {num}) (by decide +kernel)

#print axioms localOffset25
end A325480Modular.AnchorCertificate
''')
payload={'scope':'seed 25, first offset, actual registered imported definitions','nodes':34,'hashes':{p.name:hashlib.sha256(p.read_bytes()).hexdigest()for p in (core,data,sample)}}
(out/'manifest.json').write_text(json.dumps(payload,indent=2)+'\n');print(payload)
