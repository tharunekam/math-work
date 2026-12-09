"""Emit small Lean certificates for an ordered stream of complete incidence forms."""
import json
from pathlib import Path
root = Path(__file__).resolve().parent
groups = json.loads((root/'rank-seven-witnesses.json').read_bytes())
def literal(row):
    return '['+','.join(map(str,row))+']'
for i,(core,words) in enumerate(groups):
    c = literal(core)
    m = f'E19OrbitCore{i:03d}'
    lines = ['import E19TwelveQuick','namespace E19TwelveOrbit','set_option maxRecDepth 100000',
             'set_option maxHeartbeats 0',f'theorem core{i:03d} : CoreGood {c} :=',
             f'  core_of_verified {c} {literal(words)} (by decide +kernel)',
             f'#print axioms core{i:03d}','end E19TwelveOrbit']
    (root/(m+'.lean')).write_text('\n'.join(lines)+'\n')
print([(i,len(w)) for i,(_,w) in enumerate(groups) if w][:10])

for g in range(22):
    ids = list(range(16*g,16*g+16))
    imports = [f'import E19OrbitCore{i:03d}' for i in ids]
    out = [*imports,'import SevenCoreParts','namespace E19TwelveOrbit','open E19Seven',
           f'theorem checkedGroup{g:02d} (c : List Nat) (hc : c ∈ corePart{g}) : CoreGood c := by',
           f'  simp only [corePart{g},List.mem_cons,List.not_mem_nil,or_false] at hc',
           '  rcases hc with '+' | '.join('h' for i in ids)+' <;> subst c',
           *[f'  · exact core{i:03d}' for i in ids],f'#print axioms checkedGroup{g:02d}',
           'end E19TwelveOrbit']
    (root/f'E19OrbitGroup{g:02d}.lean').write_text('\n'.join(out)+'\n')
total = ['import SevenLiteralCores',*[f'import E19OrbitGroup{g:02d}' for g in range(22)],
         'namespace E19TwelveOrbit','open E19Seven E19SupportCapacity',
         'theorem all_rank_seven {cols : List Nat} (h : cols ∈ sevenColumnsAt 12) : Classified cols := by',
         '  apply classify_from_cores _ h','  intro c hc','  rw [every_literal_core] at hc',
         '  simp only [literalCores,List.mem_append] at hc',
         '  rcases hc with '+' | '.join('h' for g in range(22)),
         *[f'  · exact checkedGroup{g:02d} c h' for g in range(22)],
         '#print axioms all_rank_seven','end E19TwelveOrbit']
(root/'E19OrbitAll.lean').write_text('\n'.join(total)+'\n')
