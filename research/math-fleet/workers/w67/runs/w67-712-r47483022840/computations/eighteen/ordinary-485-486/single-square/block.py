from itertools import product,permutations,combinations_with_replacement
import collections
def score(v):
 t,a,b,c,d=v;L=a+b+c+d
 return 4*(a*(t-b)**2+b*(t-c)**2+c*(t-d)**2+d*(t-a)**2)+8*a*b*d-t**3+max(t-L,0)**3
def plus(*v):return tuple(map(sum,zip(*v)))
def polar(u,v,w):
 return score(plus(u,v,w))-(score(plus(u,v))+score(plus(u,w))+score(plus(v,w)))+score(u)+score(v)+score(w)
def cone(perm):
 rank=[perm.index(i) for i in range(4)];result=[]
 for k in range(5):
  f=[int(v>=k) for v in rank]
  a=[f[0]]+[f[i]-f[i-1]+int(rank[i]<rank[i-1]) for i in range(1,4)]
  result.append((1,*a))
 return result
if __name__=='__main__':
 print('grid', min((score((16,*x)),x) for x in product(range(17),repeat=4)))
 t=collections.Counter()
 for p in permutations(range(4)):
  v=cone(p)
  assert (max(sum(x[1:]) for x in v)<=1 or min(sum(x[1:]) for x in v)>=1)
  vals=[(polar(v[i],v[j],v[k]),i,j,k) for i,j,k in combinations_with_replacement(range(5),3)]
  t[min(x[0] for x in vals)]+=1
 print('minima',t)
