from itertools import combinations, permutations
from functools import lru_cache
import json
M=(0,2,5,8,13,17,22)
counts=dict(maxN=5, graphs=0,pathGrafts=0,joinGrafts=0,cycleGrafts=0,rankEnvelopeChecks=0,pathObstructionChecks=0,matchingObstructionChecks=0,cycleObstructionChecks=0)
def rank_dp(adj):
    @lru_cache(None)
    def r(s):
        if not s:return 0
        b=s&-s;i=b.bit_length()-1;t=s^b
        return max(r(t),1+r(t&~adj[i]))
    return r((1<<len(adj))-1)
def main():
  for n in range(6):
    pairs=list(combinations(range(n),2));full=(1<<n)-1
    for bits in range(1<<len(pairs)):
      adj=[0]*n
      for k,(i,j) in enumerate(pairs):
        if bits>>k&1:
          if adj[i]&adj[j]:break
          adj[i]|=1<<j;adj[j]|=1<<i
      else:
        counts['graphs']+=1
        ind=[s for s in range(full+1) if all(not(s>>i&1 and s&adj[i]) for i in range(n))]
        ranks=[max(I.bit_count() for I in ind if I&s==I) for s in range(full+1)]
        a=ranks[full];budget=M[a]-n;P=[s for s in ind if ranks[full&~s]<a]
        def check(L,E,key):
          U=adj+[0]*len(L)
          for k,s in enumerate(L):
            U[n+k]=s
            for i in range(n):
              if s>>i&1:U[i]|=1<<(n+k)
          for i,j in E:U[n+i]|=1<<(n+j);U[n+j]|=1<<(n+i)
          direct=rank_dp(U);formula=0
          for J in range(1<<len(L)):
            if any(J>>i&1 and J>>j&1 for i,j in E):continue
            union=0
            for i,s in enumerate(L):
              if J>>i&1:union|=s
            formula=max(formula,J.bit_count()+ranks[full&~union])
          assert direct==formula
          counts[key]+=1
          if direct<=a:
            assert len(L)<=budget
            counts['rankEnvelopeChecks']+=1
          return direct
        for i,A in enumerate(P):
          for B in P[i:]:
            high=ranks[full&~(A|B)]<=a-2
            for j,C in enumerate(P):
              if C&(A|B):continue
              r=check((A,B,C),((0,2),(1,2)), 'pathGrafts')
              if budget==2:
                assert not high and r==a+1
                counts['pathObstructionChecks']+=1
              if not high:continue
              for D in P[j:]:
                if D&(A|B) or ranks[full&~(C|D)]>a-2:continue
                check((A,B,C,D),((0,2),(0,3),(1,2),(1,3)), 'joinGrafts')
                assert budget!=3
                counts['matchingObstructionChecks']+=1
        for L0 in combinations(P,5):
          if any(A&B for A,B in combinations(L0,2)):continue
          for tail in permutations(L0[1:]):
            if tail[0]>tail[-1]:continue
            L=(L0[0],)+tail
            E=tuple((i,j) for i,j in combinations(range(5),2) if j-i not in (1,4))
            check(L,E,'cycleGrafts')
            if budget==4:
              assert any(ranks[full&~(L[i]|L[(i+1)%5])]>a-2 for i in range(5))
              counts['cycleObstructionChecks']+=1
  counts['passed']=True
  print(json.dumps(counts,indent=2))
if __name__=='__main__':main()
