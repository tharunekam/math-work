from h4_probe import bound
import sys
ds=[256,512,768,1024,1189,1536,2048,3072,4096,8192,16384,32768]
for s in map(int,sys.argv[1:]):
 def best(W):
  return min((bound(s,W,d,sh),d,sh) for d in ds for sh in (0,d//2))
 lo=2;hi=min(2**s,8192*s**3)
 if best(hi)[0]>=hi:print(s,'no',flush=True);continue
 while hi-lo>max(5,hi//60):
  mid=(lo+hi)//2
  if best(mid)[0]<mid:hi=mid
  else:lo=mid
 print(s,hi,best(hi),hi/2**s,flush=True)
