from math import comb
def lists(remaining,last,total,cap):
 if remaining==0:
  if total==0:yield ()
  return
 if total<last*remaining:return
 a,r=divmod(total,remaining)
 if (remaining-r)*comb(a,2)+r*comb(a+1,2)>cap:return
 for d in range(last,min(15,total//remaining)+1):
  for tail in lists(remaining-1,d,total-d,cap-comb(d,2)):yield (d,*tail)
def least_blanks(p,i,D=62):
 d=p[i];weights=[v-1 for v in p[:i]+p[i+1:]]
 for b in range(16-d):
  if comb(d,2)+sum(weights[:15-d-b])<=105-D:return b
 return 16
if __name__=='__main__':
 out={}
 for p in lists(16,0,89,226):
  h=226-sum(comb(x,2)for x in p);bs=[least_blanks(p,i)for i in range(16)]
  a=out.setdefault(h,[0,16,16,0]);a[0]+=1;a[1]=min(a[1],min(bs));a[2]=min(a[2],sum(sorted(bs)[:2]));a[3]=max(a[3],bs.count(0))
 print(out)
