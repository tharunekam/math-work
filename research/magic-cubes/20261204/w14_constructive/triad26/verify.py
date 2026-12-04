from bases import *
from itertools import product
def read(path):
 rows=[]
 for s in Path(path).read_text().splitlines():
  if s.startswith('STATS'):break
  q=s.split();a,b,t=[F(int(q[k]),int(q[k+1])) for k in [0,2,4]];assert a/b==t and a>b>0;rows.append((a,b,t))
 return rows
def go(f,g,log,D,r1=9,r2=10):
 aa=read(f);bb=read(g);ok=[]
 for line in Path(log).read_text().splitlines():
  i,j,v=map(int,line.split());A,B,r=aa[i];C,E,s=bb[j]
  for r,s in [(r,s if not v else 1/s),(1/r,1/s if not v else s)]:
   row=(F(1),r,r*s)
   scale7=rc((1+(r*s)**3)/D);scale9=rc((1+r**3)/ds[r1]);scale10=rc((r**3+(r*s)**3)/ds[r2])
   assert scale9 and scale10
   if scale7 is None:continue
   assert (scale9**3*ds[r1],scale10**3*ds[r2],scale7**3*D)==(1+r**3,r**3+(r*s)**3,1+(r*s)**3)
   print('EXACT ORIGINAL ROW',i,j,v,*map(str,row),flush=True);ok.append([str(t) for t in row])
 print('local entries',len(Path(log).read_text().splitlines()),'exact projective rows',len(ok),'distinct globally distinct rows',len({tuple(r) for r in ok if len(set(r))==3}))
if __name__=='__main__':
 if sys.argv[1]=='control':
  a=read(sys.argv[2])[0][2];b=read(sys.argv[3])[0][2];z=a*b;print(z.numerator**3+z.denominator**3)
 else:go(*sys.argv[1:4],*map(int,sys.argv[4:]))
