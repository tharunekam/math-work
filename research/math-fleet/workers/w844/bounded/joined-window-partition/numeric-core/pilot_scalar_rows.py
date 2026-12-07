from pathlib import Path
import re,json
p=Path(__file__).resolve().parent;s=(p/'ScalarQuick.lean').read_text();parts=s.split('\n\n')
gate=re.compile(r'private noncomputable def (c(\d+)_(\d+)) : PLift \((.+)\) := ⟨by decide \+kernel⟩')
header=s[:s.index('set_option maxRecDepth')]
data=[];gs={}
for match in gate.finditer(s):
 name,j,i,formula=match.groups();gs[name]=formula
 if (j,i) in [('0','0'),('0','14'),('1','11')]: data.append('set_option maxRecDepth 200000 in\nset_option maxHeartbeats 4000000 in\nnoncomputable def '+name+' : PLift ('+formula+') := ⟨by decide +kernel⟩')
for j,aa in enumerate([983040,1015808]):
 m=re.search(r'theorem s'+str(aa)+r' : (.*?\n.*?\n.*?⟩)',s,re.S);assert m
 goal,rhs=m[1].split(' :=\n',1);hs='\n'.join('    ('+'c'+str(j)+'_'+str(i)+' : '+gs['c'+str(j)+'_'+str(i)]+')' for i in range(15))
 thm='set_option maxRecDepth 200000 in\nset_option maxHeartbeats 4000000 in\ntheorem useRow'+str(j)+'\n'+hs+' : '+goal+' :=\n'+rhs.replace('.down','')
 (p/(f'ScalarGlue{j}.lean')).write_text(header+thm+'\nend W844MiddleSlice4_1.ScalarRows\n#print axioms W844MiddleSlice4_1.ScalarRows.useRow'+str(j)+'\n')
for n,term in enumerate(data):
 name=next(v for v in gs if 'def '+v+' :' in term)
 (p/(f'ScalarGatePilot{n}.lean')).write_text(header+term+'\nend W844MiddleSlice4_1.ScalarRows\n#print axioms W844MiddleSlice4_1.ScalarRows.'+name+'\n')
