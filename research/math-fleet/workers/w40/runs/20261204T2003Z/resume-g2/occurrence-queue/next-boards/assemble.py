"""Compose verified ≤96-row cases and a disjoint cheap-work tranche under a fresh Lean namespace."""
from pathlib import Path
import sys,json,subprocess
here=Path(__file__).resolve().parent;old=here.parent/'small-boards'
sys.path.insert(0,str(old));from root import generate
wd,base,units=map(Path,sys.argv[1:])
oldRows=json.loads((old/'manifest.json').read_bytes());newRows=json.loads((here/'manifest.json').read_bytes());m=sorted(oldRows+newRows,key=lambda x:x['i']);indices=[x['i'] for x in m];assert len(m)==136 and len(set(indices))==136
(here/'combined-manifest.json').write_text(json.dumps(m,indent=2)+'\n')
p=wd/'Root852.lean';generate(indices,base,p);s=p.read_text().replace('namespace W40CheapBoards\n','namespace W40MoreBoards\nopen W40CheapBoards\n').replace('end W40CheapBoards','end W40MoreBoards').replace('#print axioms W40CheapBoards.exactTarget','#print axioms W40MoreBoards.exactTarget');p.write_text(s)
c=wd/'Count852.lean';subprocess.run([sys.executable,old/'count.py',units,here/'combined-manifest.json',c],check=True);s=c.read_text().replace('import Root917','import Root852').replace('W40CheapBoards','W40MoreBoards').replace('= 917 := by','= 852 := by');c.write_text(s)
