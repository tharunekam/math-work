from math import comb
def minimum_rows(m,total):
 if m==0:return 0 if total==0 else None
 if total<0 or total>15*m:return None
 d,r=divmod(total,m);return (m-r)*comb(d,2)+r*comb(d+1,2)
def smallest(b,D):
 best=10000;w=None
 for p in range(16-b):
  k=15-p-b
  for s in range(k,89-p+1):
   if comb(p,2)+s-k>105-D:continue
   x=minimum_rows(k,s); y=minimum_rows(15-k,89-p-s)
   if x is None or y is None:continue
   f=comb(p,2)+x+y
   if f<best:best,w=f,(p,k,s)
 return best,w
if __name__=='__main__':
 for D in range(62,67):
  print('D',D,[(b,smallest(b,D))for b in range(4)])
