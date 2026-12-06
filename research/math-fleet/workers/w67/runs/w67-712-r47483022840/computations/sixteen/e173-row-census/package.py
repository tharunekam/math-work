import argparse
import csv
import hashlib
import json
from pathlib import Path

root=Path(__file__).resolve().parents[1]
ap=argparse.ArgumentParser()
ap.add_argument('folder',type=Path)
args=ap.parse_args();d=args.folder;request_dir=d/'requests';request_dir.mkdir(exist_ok=True)
def blob(p):
 data=p.read_bytes()
 return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def rec(module,path,names):
 return dict(module='FleetHelpers.'+module,git_blob=blob(path),exports=['FleetHelpers.'+module+'.'+n for n in names])
def dump(path,data):path.write_text(json.dumps(data,indent=2)+'\n')
summary=json.loads((d/'cohort.json').read_text())
pages=summary['pages'];assert summary['classes']==1461 and summary['assignments']==10266
core=json.loads((root/'row-census-checker.request.json').read_text())['helpers'][0]
base=rec('DirectedCensusData',root/'DirectedCensusData.lean',['Case.covers','Case.witness_valid','combine'])
template=json.loads((root/'row-census-checker.request.json').read_text())
def request(helpers,purpose):
 return dict(template,helpers=helpers,purpose=purpose)
for i,page in enumerate(pages):
 dump(request_dir/(page['module'].split('.')[-1]+'.json'),request([core,base,page],
   'Strictly evaluate each listed case certificate for the 13-colour E173/h≤16 census. Case.Full checks all ordinary quartets, fork threshold coverage and all emitted witnesses.'))
def joined(name,members):
 text=''.join('import '+m['module']+'\n' for m in members)
 text+='\nnamespace FleetHelpers.'+name+'\nopen FleetHelpers.DirectedCensusData\n'
 text+='def cases : List Case := '+' ++ '.join(m['module']+'.cases' for m in members)+'\n'
 term=members[-1]['module']+'.all_valid'
 for m in reversed(members[:-1]):term='combine '+m['module']+'.all_valid ('+term+')'
 text+='theorem all_valid : ∀ s∈cases,s.Full := '+term+'\n'
 return text
groups=[]
for k,start in enumerate(range(0,len(pages),12)):
 name='DirectedCensusGroup'+str(k).zfill(2)
 members=pages[start:start+12]
 f=d/(name+'.lean');f.write_text(joined(name,members)+'end FleetHelpers.'+name+'\n')
 groups.append(rec(name,f,['all_valid']))
name='DirectedCensusAll'
text=joined(name,groups)
text+='''set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem ordinary_indices : cases.map Case.number=List.range 1461 := by decide +kernel
theorem number_of_assignments : (cases.map fun s=>s.assignments.length).sum=10266 := by decide +kernel

theorem all_orientations (s : Case) (hs : s∈cases) (r : V→Finset V)
    (asym : ∀ i j,j∈r i → i∉r j)
    (free : ∀ i j k,j∈r i → k∈r i → s.ordinary i j k=false)
    (enough : 97≤FleetHelpers.DirectedRowCensus.score s.order r) : s.order.map r∈s.roster :=
  s.covers (all_valid s hs).1 r asym free enough

theorem every_witness (s : Case) (hs : s∈cases) (w : List ℕ) (hw : w∈s.assignments) :
    s.Witness w := s.witness_valid (all_valid s hs) w hw

end FleetHelpers.DirectedCensusAll
'''
path=d/(name+'.lean');path.write_text(text)
end=rec(name,path,['all_valid','ordinary_indices','number_of_assignments','all_orientations','every_witness'])
full=request([core,base]+pages+groups+[end],
 'Verify complete directed-row coverage across all 1,461 supplied 13-colour E173 shapes, exact ordinary counts and tetrahedron checks, all 10,266 explicit 98-fork witnesses, and the equality of the ordered index list with range 1461. The inherited ordinary classification source is separately pinned by the native receipt.')
dump(d/'checker.request.json',full)
static=list(csv.DictReader((root/'row-cohort/cost2500.tsv').open(),delimiter='\t'))
fuel=list(csv.DictReader((root/'row-cohort/cost_fuel.tsv').open(),delimiter='\t'))
stats={'ordinary_sha256':summary['ordinary_sha256'],'cases':len(fuel),'witnesses':sum(int(q['found']) for q in fuel),'pages':len(pages),
       'fuel_zero_cases':sum(int(q['slack'])<=5 for q in static),'native_row_nodes_fuel156':sum(int(q['nodes']) for q in fuel),
       'native_oracle_nodes_fuel156':sum(int(q['oracle']) for q in fuel),'maximum_native_row_nodes':max(int(q['nodes']) for q in fuel),'emitted_helper_modules':len(full['helpers'])}
dump(d/'semantic-receipt.json',stats)
print(stats)
