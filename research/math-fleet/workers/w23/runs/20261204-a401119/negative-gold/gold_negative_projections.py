import re,json
from pathlib import Path
from cyclotomic_cert import power,pmul
rows=[]
for n,red,path,term in [(10,9,'audit_prs/publicguard/r64fix76/TenPacked.lean','def tenNegativeRows'),(14,43,'audit_prs/publicguard/n14-102/FourteenModel.lean','def fourteenBadRows')]:
 s=Path(path).read_text().split(term,1)[1].split('end',1)[0]; M=2**n-1;P=2**n|red
 old=[(int(d),int(b),[int(x) for x in L.split(',')]) for d,b,L in re.findall(r'\((\d+),(\d+),\[([0-9,]+)\]\)',s)]
 assert len(old)==(25 if n==10 else 373),len(old)
 for k in range(2,n//2+1,2):
  e=M-(2**k+1)
  for d,b,pts in old:
   rr=pow(d,-1,M)
   matches=[(j,i) for j in range(n) for i in (False,True) if (2**j*(rr if i else d))%M==e]
   if not matches:continue
   j,rev=matches[0];pts0=list(pts)
   if rev:
    invb=power(b,M-1,P,n)
    pts=[pmul(power(x,d,P,n),invb,P,n) for x in pts]
    b=power(invb,rr,P,n)
   target=power(b,2**j,P,n)
   assert len({v for x in pts for v in (x,x^1)})==6
   assert all(power(x,e,P,n)^power(x^1,e,P,n)==target for x in pts)
   row=dict(n=n,red=red,k=k,d=e,b=target,x=pts,source_d=d,source_x=pts0,used_inverse=rev,rotation=j)
   print(row);rows.append(row);break
  else:raise ValueError((n,k,e))
Path('root_cubic/negative_gold_projection_rows.json').write_text(json.dumps(rows,indent=2)+'\n')
