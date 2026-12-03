from top_transport import C,min_upper
def inspect(n,g,s):
 q,b=divmod(2*n-2-2*s,n)
 if q:return None
 us=range(max(0,s-n+g),min(g,s)+1);vs=range(max(0,b-n+g),min(g,b)+1)
 rows=[[],[]]
 for u in us:
  ss=[[],[]]
  for v in vs:
   L=2*u+v; weight=C(g,u)*C(n-g,s-u)*C(g,v)*C(n-g,b-v)
   pa=(g-1)**L*g**(3*g+2-L)
   pb=L*(g-1)**(L-1)*g**(3*g+2-L) if L else 0
   ds=(pa-(g-u)*(g-v)*g**(3*g),2*pa+pb-(g-u)*(2*g-v)*g**(3*g))
   for j,d in enumerate(ds):ss[j].append(d*weight)
  for j in (0,1):rows[j].append(ss[j])
 return [min_upper(r)<0 for r in rows]
if __name__=='__main__':
 from sys import argv
 for n in map(int,argv[1:]):
  bad=[((g,s),t) for g in range(2,n+1) for s in range(n) if (t:=inspect(n,g,s)) and any(t)]
  print(n,len(bad),bad[:25],flush=True)
