from pathlib import Path
import hashlib,json,sys

def blob(p):
 b=p.read_bytes()
 return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()

def save(path,v):path.write_text(json.dumps(v,indent=2)+'\n')
root=Path(__file__).resolve().parent
d=Path(sys.argv[1]); template=json.loads((d/'checker.request.json').read_text())
helpers=template['helpers'].copy()
body="""import FleetHelpers.DirectedCensusAll

namespace FleetHelpers.DirectedCensusMetrics
open FleetHelpers.DirectedCensusData FleetHelpers.DirectedRowCensus
open FleetHelpers.DirectedCensusAll

def arcCount (z : List (Finset V)) : ℕ := (z.map Finset.card).sum

def forkCount (z : List (Finset V)) : ℕ := (z.map forks).sum

def metrics (s : Case) : Bool :=
  decide s.roster.Nodup && s.roster.all (fun z=>decide (arcCount z=57 ∧ forkCount z=98))

set_option maxRecDepth 200000
set_option maxHeartbeats 0

"""
for i in range(11):
 g=f'FleetHelpers.DirectedCensusGroup{i:02d}.cases'
 body+=f'private theorem group{i:02d} : {g}.all metrics=true := by decide +kernel\n'
body+="""

theorem all_metrics : cases.all metrics=true := by
  simp only [cases,List.all_append,group00,group01,group02,group03,group04,group05,
    group06,group07,group08,group09,group10,Bool.and_self]

theorem distinct_roster (s : Case) (hs : s∈cases) : s.roster.Nodup := by
  have yes := List.all_eq_true.mp all_metrics s hs
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1

theorem witness_counts (s : Case) (hs : s∈cases) (z : List (Finset V)) (hz : z∈s.roster) :
    arcCount z=57 ∧ forkCount z=98 := by
  have yes := List.all_eq_true.mp all_metrics s hs
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).2 z hz)

theorem assignments_at_threshold (s : Case) (hs : s∈cases) (r : V→Finset V)
    (asym : ∀ i j,j∈r i → i∉r j)
    (free : ∀ i j k,j∈r i → k∈r i → s.ordinary i j k=false)
    (enough : 97≤score s.order r) :
    (s.order.map fun i=>(r i).card).sum=57 ∧ score s.order r=98 := by
  simpa [arcCount,forkCount,score,List.map_map,Function.comp_def] using
    witness_counts s hs (s.order.map r) (all_orientations s hs r asym free enough)

end FleetHelpers.DirectedCensusMetrics
"""
body=body.replace('group10,Bool.and_self]', 'group10]')
p=root/'DirectedCensusMetrics.lean';p.write_text(body)
mod='FleetHelpers.DirectedCensusMetrics'
helpers.append(dict(module=mod,git_blob=blob(p),exports=[mod+'.'+s for s in ['all_metrics','distinct_roster','witness_counts','assignments_at_threshold']]))
save(root/'checker.request.json',dict(template,purpose='Check pairwise distinctness of the directed rosters as actual lists of Fin 13 subsets, and prove that every admissible orientation above the 97-fork threshold has exactly 57 arcs and 98 forks.',helpers=helpers))
files=['DirectedCensusMetrics.lean','checker.request.json','generate.py']
save(root/'packet.json',[dict(path=f,local=str((root/f).relative_to(Path.cwd())),sha=blob(root/f))for f in files])
print(blob(root/'packet.json'))
