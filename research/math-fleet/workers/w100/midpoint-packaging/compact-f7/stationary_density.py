"""Extract the midpoint jet-to-stationary-maximum implication from the established declaration graph."""
import gzip,hashlib,json,re,sys
from collections import defaultdict
from pathlib import Path

PREFIX='EuclideanMidpointRigidity.'
ROOTS=['K_neg_coeff','exists_maximizing_section_on_subpatch','HasMaximizingSection.stationary','stationaryMaximum_of_amplitude_zero','amplitude_eq_zero_iff','amplitude_nonneg']
TARGET='''
noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity

/-- The fourth and sixth midpoint identities supply stationary maximizing directions densely. -/
theorem dense_stationaryMaximum_of_midpoint_jets {d : ℕ} {Ω : Set (Space d)} {C : Space d → Cubic d}
    (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω) (jets : MidpointJetEquations Ω C) :
    Dense {p : Ω | StationaryMaximum C p} := by
  apply dense_iff_inter_open.mpr
  intro U hU hnU
  let W := ((↑) : Ω → Space d) '' U
  have hW : IsOpen W := hΩ.isOpenMap_subtype_val _ hU
  have sub : W ⊆ Ω := by rintro _ ⟨x, _, rfl⟩; exact x.property
  by_cases hz : ∃ x ∈ W, C x = 0
  · obtain ⟨x, ⟨p, hp, rfl⟩, he⟩ := hz
    exact ⟨p, hp, stationaryMaximum_of_amplitude_zero ((amplitude_eq_zero_iff _).mpr he)⟩
  · have pos (x : Space d) (hx : x ∈ W) : 0 < amplitude (C x) := by
      refine lt_of_le_of_ne (amplitude_nonneg _) (fun eq ↦ hz ⟨x, hx, ?_⟩)
      exact (amplitude_eq_zero_iff _).mp eq.symm
    obtain ⟨x, ⟨p, hp, rfl⟩, sectionAt⟩ :=
      exists_maximizing_section_on_subpatch hW (hnU.image _) (hC.mono sub) (jets.mono sub) pos
    exact ⟨p, hp, sectionAt.stationary⟩

#print axioms dense_stationaryMaximum_of_midpoint_jets
end EuclideanMidpointRigidity
end
'''
def run(source_file,index_file,graph_file,tool_dir,target, *, additional_roots=()):
    source=source_file.read_bytes();ranges=json.loads(index_file.read_bytes())
    assert hashlib.sha256(source).hexdigest()==ranges['sha256']=='d9e1a10605d4cb0739713ec60be6aec48caf1e33eadf636eadd1cc26ca6e99a8'
    sys.path.insert(0,str(tool_dir.resolve()))
    from source_graph import command_nodes
    records={a['name']:a for a in map(json.loads,gzip.open(graph_file,'rt'))}
    def normalize(name):return re.sub(r'^_private\..*?\.\d+\.','',name)
    active=set();todo=[PREFIX+n for n in ROOTS]+[PREFIX+'MidpointJetEquations.mono', *additional_roots]
    while todo:
        name=todo.pop()
        if name in active or name not in records:continue
        active.add(name);todo.extend(records[name]['dependencies'])
    all_names=defaultdict(set);kept=defaultdict(set)
    for name,row in records.items():
        n=normalize(name);u=row['module'];all_names[u].add(n)
        if name in active:kept[u].add(n)
    lines=source.decode().splitlines(keepends=True)
    parts=lines[:ranges['modules'][0]['start']-1]
    for item in ranges['modules']:
        u=item['module']
        if u not in kept:continue
        text=''.join(lines[item['start']-1:item['end']]);ls,nodes=command_nodes(u,text);remove=set()
        for node in nodes:
            n=node.name
            keep=n in kept[u] or any(name.startswith(n+'.') for name in kept[u])
            if n in all_names[u] and not keep:remove.update(range(node.start,node.end))
        parts+=[''.join(l for j,l in enumerate(ls) if j not in remove),'\n']
    out=''.join(parts)+TARGET
    out=out.replace('FiniteDimensional.complete (𝕜 := ℝ)','FiniteDimensional.complete ℝ')
    target.write_text(out)
    data=dict(native_nodes=len(active),native_modules=len(kept),utf8_bytes=len(out.encode()),sha256=hashlib.sha256(out.encode()).hexdigest())
    print(json.dumps(data));return data
if __name__=='__main__':run(*(Path(p) for p in sys.argv[1:]))
