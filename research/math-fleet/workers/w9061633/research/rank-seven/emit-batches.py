from itertools import combinations
from pathlib import Path
r=Path(__file__).resolve().parent
pairs=list(combinations(range(6),2))
cells={m:sum(1<<j for j,(x,y) in enumerate(pairs) if m>>x&1 and m>>y&1) for m in range(64)}
def gen(left,depth):
    if not left:yield [];return
    if not depth:return
    q=left&-left
    for m,c in cells.items():
        if c&q and c&left==c:
            for tail in gen(left^c,depth-1):yield [m]+tail
cores=list(gen(32767,13));assert len(cores)==352
import json
groups=[cores[i:i+16] for i in range(0,len(cores),16)]
out=r/'batches';out.mkdir(exist_ok=True)
ds='import SevenOrbitSound\nnamespace E19Seven\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
for j,group in enumerate(groups):ds+=f'def corePart{j} : List (List Nat) := '+json.dumps(group,separators=(',',':'))+'\n'
ds+='def literalCores := '+' ++ '.join('corePart'+str(i) for i in range(len(groups)))+'\n'
(out/'SevenCoreParts.lean').write_text(ds+'end E19Seven\n')
ds='import SevenCoreParts\nimport SevenCoreLayer13\nnamespace E19Seven\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
ds+='theorem every_literal_core : cores=literalCores := by\n'
ds+='  change partitions highSites pairCells 13 '+json.dumps(list(range(15)),separators=(',',':'))+'=literalCores\n'
ds+='  rw [reachescached13_32767] <;> decide +kernel\nend E19Seven\n#print axioms E19Seven.every_literal_core\n'
(out/'SevenLiteralCores.lean').write_text(ds)
for j in range(len(groups)):
    (out/f'SevenPart{j:02}.lean').write_text('import SevenCoreParts\nnamespace E19Seven\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'+f'theorem part{j}_checks : corePart{j}.all validatedCore=true := by decide +kernel\nend E19Seven\n#print axioms E19Seven.part{j}_checks\n')
imports='import SevenLiteralCores\n'+'\n'.join(f'import SevenPart{j:02}' for j in range(len(groups)))
target=imports+'\nnamespace E19Seven\ntheorem seven_rank_models_classified {cols : List Nat} (h : cols∈sevenColumns) : Classified cols := by\n  apply checked_columns _ h\n  rw [every_literal_core]\n  simp only [literalCores,List.all_append,'+','.join(f'part{j}_checks' for j in range(len(groups)))+',Bool.and_self]\nend E19Seven\n#print axioms E19Seven.seven_rank_models_classified\n'
(out/'SevenRankClassified.lean').write_text(target)
