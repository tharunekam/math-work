from ast import literal_eval
from pathlib import Path
h=Path(__file__).resolve().parent
j=literal_eval((h/'perp_nine_filtered.gp').read_text().strip().split('=')[1][:-1]);a=[literal_eval(s.split(' ',1)[1]) for s in (h/'perp_nine_wild.log').read_text().splitlines()[1:]];vv,tg=a
sol=[]
for js,ex in j:
 fixed=[0]+[2*i+k for i,k in enumerate(js) if k]
 v=[(sum(vv[i][k] for i in fixed)+sum(t*e[k] for t,e in zip(ex,vv[-4:])))%3 for k in range(len(vv[0]))]
 if v in tg:sol.append([js,ex])
print('split survivors',len(j),'wild survivors',len(sol),'admissible local images',tg)
(h/'perp_nine_final.gp').write_text('survivors='+str(sol)+';\n')
