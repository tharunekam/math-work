"""Short-circuit packed-board writes when their propagated terminal set is empty or already present."""
from pathlib import Path
import sys
src,dst=map(Path,sys.argv[1:]);dst.mkdir(exist_ok=True,parents=True);s=src.read_text()
a=s.index('def put (a : Board)');b=s.index('theorem key_inj',a);p=s[a:b].replace('def put (','def rawPut (')
p+='''def put (a : Board) (l : Lit) (rows : Nat) : Board :=
  if rows=0 || (a.bits >>> (a.width*key l)) &&& rows == rows then a else rawPut a l rows

'''
s=s[:a]+p+s[b:];a=s.index('theorem put_good');b=s.index('def modelsClause',a);p=s[a:b].replace('theorem put_good','theorem rawPut_good').replace('row (put a l rows)','row (rawPut a l rows)').replace('[col, put,','[col, rawPut,')
p+='''theorem put_good {v : Nat → Bool} {row rows : Nat} {a : Board} {l : Lit}
    (hg : Good v row a) (hr : rows.testBit row = true → v l.1 = l.2) :
    Good v row (put a l rows) := by
  unfold put
  split
  · exact hg
  · exact rawPut_good hg hr

'''
s=s[:a]+p+s[b:];(dst/'Full.lean').write_text(s);(dst/'Common.lean').write_text('import Init\n'+s.split('\n',1)[1].split('namespace W40FullCover')[0]);print(len(s.encode()))
