"""Compare the signed atomic orientation assumptions across the exact Git target, CNF and Lean bridge."""
import hashlib,itertools,json,sys,re
from pathlib import Path
import argparse
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--parent',type=Path,required=True)
parser.add_argument('--geometry',type=Path,required=True,help='Directory containing geometric_cnf.py')
parser.add_argument('candidates',nargs='+',type=Path)
args=parser.parse_args()
pid='Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1'
canonical=args.parent
src=canonical.read_bytes()
oid=hashlib.sha1(b'blob '+str(len(src)).encode()+b'\0'+src).hexdigest()
if oid!='fed3527ea7c3182327813dc1d80cbc78b6fcfbeb':raise ValueError('wrong canonical Git object')
official=src.decode().split("def H1 : Prop :=",1)[1].split('joined 4 4 ∨ joined 5 3',1)[0]
rx=r'g (\d+) (\d+) (\d+) = (true|false)'
units=re.findall(rx,official)
assert units==[('6','7','8','true'),('7','8','9','false'),('6','7','9','false'),('6','8','9','false'),('4','5','6','true'),('8','10','11','true'),('11','12','13','true')]
assert '(g 6 7 8 = true ∧ g 7 8 9 = false ∧ g 6 7 9 = false ∧ g 6 8 9 = false ∧ g 4 5 6 = true)' in official
assert '(g 8 10 11 = true ∧ g 11 12 13 = true)' in official
sys.path.insert(0,str(args.geometry.resolve()))
from geometric_cnf import instance
vs,rows=instance()
col={t:i for i,t in enumerate(itertools.combinations(range(16),3),1)}
signed=[col[tuple(map(int,t[:3]))]*(1 if t[3]=='true' else -1) for t in units]
assert [c for _,c in rows[-7:]]==[(v,) for v in signed]
assert len(vs)==1040 and len(rows)==35751
cnf=('p cnf %d %d\n'%(len(vs),len(rows))+''.join(' '.join(map(str,c))+' 0\n' for _,c in rows)).encode()
candidates=args.candidates
checked=[]
for f in candidates:
 lean=f.read_text()
 su=lean.split('def units : List W40Rules.Unit := [',1)[1].split(']',1)[0]
 assert re.findall(r'\(\((\d+),(\d+),(\d+)\),(true|false)\)',su)==units
 bridge=lean.split('theorem semanticToStep',1)[1].split('end W93Bridge',1)[0]
 imp=re.findall(rx,bridge.split('Outcome g) :',1)[0]);assert imp==units
 parent_constant='OMA.R_'+pid.replace('.','_')+'.H1'
 assert parent_constant+' := by' in bridge
 assert 'intro hp no5 _ no6 hbase hbranch' in bridge
 assert 'obtain ⟨h678, h789, h679, h689, h456⟩ := hbase' in bridge
 assert 'obtain ⟨h8_10_11, h11_12_13⟩ := hbranch' in bridge
 assert 'solve g hp h678 h789 h679 h689 h456 h8_10_11 h11_12_13' in bridge
 assert lean.splitlines()[0]=='import OMAReductions.R_'+pid.replace('.','_')
 assert lean.count('theorem OMA.solution : '+parent_constant+' := by')==1
 checked.append([f.name,len(lean.encode()),hashlib.sha256(lean.encode()).hexdigest()])
print(json.dumps({'canonical_base':'277aaaba40beec606c278c82e0e07cebeccdcc6b','canonical_blob':oid,'target':pid+'.H1','seven_units':units,'signed_dimacs_units':signed,'cnf_sha256':hashlib.sha256(cnf).hexdigest(),'checked_sources':checked},indent=2))
