from discovery import *
def check(n):
 r=2*n-2; R=Counter();sh=right_measure(n)
 den=lcm(*(p.denominator for p in sh.values()))
 for shape,p in sh.items():
  for w,v in shape_measure(shape).items():
   R[w]+=int(den*p)*v
 for t in reversed(range(1,r)):
  for w in range(1<<(t-1),1<<t):
   R[w]=R[2*w]+R[2*w+1]
 worst=(Fraction(1),None);bad=0
 for w,p in list(R.items()):
  if not p or w%2==0:continue
  t=w.bit_length();k=w.bit_count()
  for j in range(1,r-t+1):
   rat=Fraction(R[w<<j]*n**j,p*k**j)
   if rat>1:
    if rat>worst[0]:worst=rat,(bin(w),j)
    bad+=1
 print(n,bad,worst,flush=True)
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):check(n)
