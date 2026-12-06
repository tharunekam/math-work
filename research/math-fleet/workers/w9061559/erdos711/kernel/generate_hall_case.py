"""Generate a sparse finite Hall certificate using real consecutive multiples."""
import json,sys
from pathlib import Path
j=json.loads(Path(sys.argv[1]).read_text())
n=int(j['n']);L=int(j['slots'])+1;m=int(j['offset'])
rows=j['rows']; slots=j['neighbor_positions']
assert len(set(rows))==len(rows) and all(1<=d<=n for d in rows)
assert len(slots)<len(rows)
hit=set()
lines=[]
for d in rows:
    lo=m//d
    count=(m+L-1)//d-lo
    positions=[(lo+i)*d-m for i in range(1,count+1)]
    hit.update(positions)
    assert all(v in slots for v in positions)
    lines.append(f'  · exact coverProgression {d} {m} {L} {lo} {count} slots (by decide) (by decide) (by decide)')
assert hit==set(slots)
fmt=lambda xs:'['+', '.join(map(str,xs))+']'
body=f'''import ProgressionCertificate

namespace WindowCertificate.Case{n}

private def rows : List (Fin {n}) := {fmt([x-1 for x in rows])}
private def slots : List Nat := {fmt(slots)}

/-- These {len(rows)} distinct moduli have only {len(slots)} eligible offsets in the open interval. -/
theorem no_tuple : ¬ HasTuple {n} {m} {L} := by
  apply noTupleOfCertificate rows slots (by decide) (by decide)
  intro i hi
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with {' | '.join(['rfl']*len(rows))}
'''
body+='\n'.join(lines)
body+=f'''

theorem minimum_length_bound (L' : Nat) (h : HasTuple {n} {m} L') : {L+1} ≤ L' := by
  apply Nat.le_of_not_gt
  intro tooSmall
  obtain ⟨a, inj, ok⟩ := h
  apply no_tuple
  refine ⟨a, inj, ?_⟩
  intro i
  obtain ⟨lo, hi, dvd⟩ := ok i
  exact ⟨lo, by omega, dvd⟩

#print axioms no_tuple
#print axioms minimum_length_bound

end WindowCertificate.Case{n}
'''
Path(sys.argv[2]).write_text(body)
