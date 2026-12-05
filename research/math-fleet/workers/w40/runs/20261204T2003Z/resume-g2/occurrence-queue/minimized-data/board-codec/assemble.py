"""Use the exact order-statistic hybrid data with terminal-parallel certified geometry."""
from pathlib import Path
import sys,json
q=Path(__file__).resolve().parent;run=q.parent.parent.parent;source,stats,work=map(Path,sys.argv[1:4])
def inline(path):return '\n'.join(l for l in path.read_text().splitlines() if not l.startswith(('import ','#print ')))+'\n'
s=source.read_text();begin=s.index('namespace W40MaskSolver');end=s.index('namespace W40FullPairs\nopen',s.index('end W40FastDenseTreeGeometry'))
piece='''namespace W40GuardedRows
abbrev index := W40NumericSearch.dense
abbrev decode := W40FullPairs.pivotAtom
def given (p q : W40Reflection.Cube) := p.map W40PairCheck.statement ++ q.map W40PairCheck.turned
end W40GuardedRows
'''+inline(run/'dense-refuter/DenseInverse.lean')+''.join(inline(run/'packed'/p) for p in ['PBoard.lean','PRows.lean','PCheck.lean'])+inline(q/'Adapter.lean')
s=s[:begin]+piece+s[end:]
rows=json.loads(stats.read_bytes())['rows'];rs=[r[4] for r in rows]
bigs=[]
for i in range(0,len(rs),24):
 w=sum(x<<(5*j) for j,x in enumerate(rs[i:i+24]));bigs.append(hex(w))
rounds='def roundWords : Array Nat := #['+','.join(bigs)+']\ndef rounds (i : Nat) := (((roundWords[i/24]?).getD 0) >>> (5*(i%24)))%32\n'
ss=s.index('def single (i : Nat)');ee=s.index('def block (j',ss)
s=s[:ss]+rounds+'''def single (i : Nat) : Bool :=
  if i < 1899 then
    if W40ExactCodec.direct i then W40PairMask.checked (cube (left (record i))) (cube (right (record i))) (W40ExactCodec.core i)
    else W40BoardCodec.full i (rounds i)
  else true
'''+s[ee:]
a=s.index('  · simp only [if_neg d] at ok',ss);b=s.index('end W40FullPairs',a)
s=s[:a]+'''  · apply W40BoardCodec.target (rounds:=rounds i) _ hp hq
    simpa only [if_neg d] using ok
'''+s[b:]
work.mkdir(parents=True,exist_ok=True);(work/'Full.lean').write_text(s);(work/'Common.lean').write_text('import Init\n'+s.split('\n',1)[1].split('namespace W40FullCover')[0]);print(len(s.encode()))
