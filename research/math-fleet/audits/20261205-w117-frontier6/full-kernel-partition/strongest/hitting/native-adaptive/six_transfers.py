"""Map each globally proved six-cell obstruction to the exact original historical signed guard via RUP."""
from pathlib import Path
import json
from original_rup import contradiction
here=Path(__file__).resolve().parent;src=next(p for p in here.parents if (p/'input/inputs/formula.cnf').is_file())/'input/inputs/formula.cnf';rows=[list(map(int,s.split()[:-1]))for s in src.read_text().splitlines()[1:]]
roster=json.loads((here.parent/'regional-first-four/canonical-roster.json').read_bytes());t=Path('/dev/shm/w117-f6-final-flip');impact=json.loads((t/'original-bcp-impact.json').read_bytes());cl=sorted(-v for v in impact['six_reds']);rows.append(cl);assert len(rows)==21603
records=[]
for i,xs in [(i,[])for i in impact['additional_contradictions']]+[(int(i),[-v])for i,vs in impact['additional_units'].items()for v in vs]:
 g=roster[i]+xs;hint=contradiction(rows,g);assert 21603 in hint;records.append(dict(id=i,guard=roster[i],additional_assumptions=xs,positive_rup_hints=hint))
(t/'original-rup-31.json').write_text(json.dumps(dict(original_clause_count=21602,clause21603=cl,checked=records),indent=2)+'\n');print('transfers',len(records),sum(len(r['positive_rup_hints'])for r in records),flush=True)
