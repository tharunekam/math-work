import json
examples=[]
for A in [[0,1,4,10,12,17],[0,2,10,24,25,29,36,42,45],[0,2,6]]:
 k=len(A);M0=k*(k-1)+1;m=(M0-1)//2;D=A[-1];g=M0-D
 S={A[j]-A[i] for i in range(k) for j in range(i+1,k)}
 assert len(S)==m and all((d in S)+(M0-d in S)==1 for d in range(1,M0))
 B=set(range(1,m+1))-S;be=sum(b%2==0 for b in B);bo=len(B)-be;delta=be-bo
 e=sum(a%2==0 for a in A);o=k-e
 assert delta==e*o-(m+1)//2
 direct=0;rows=[]
 for s in range(1,D+2):
  M=M0+2*s;ms=(M-1)//2
  C={d for d in range(1,ms+1) if d in S and M-d in S}
  mixed={b+2*s for b in B if b+2*s<=m and b+2*s not in B}
  long={M0-c for b in B for c in B if b<c and b+c==M0-2*s}
  assert not mixed&long and C==mixed|long
  direct+=len(C)
  if C:rows.append({'s':s,'r':len(C),'mixed':sorted(mixed),'long_long':sorted(long)})
 inv=sum(1 for b in B for a in range(b+1,m+1) if (a-b)%2==0 and a not in B)
 total=inv+be*bo
 assert direct==total
 assert 2*total==2*sum((m-b)//2 for b in B)+len(B)-delta*delta
 bound=None
 if B:
  assert min(B)==g
  n=(m-g)//2+1;bound=n-delta if g%2==0 else n+delta
  assert total>=bound
 examples.append({'A':A,'M0':M0,'D':D,'g':g,'B':sorted(B),'even_marks':e,'odd_marks':o,'delta':delta,'total_positive_shift_collisions':total,'forced_g_chain_lower_bound':bound,'nonzero_rows':rows})
print(json.dumps({'scope':'Only three specified actual perfect difference sets; exact transformed profiles and total-demand identities, no expanded search.','examples':examples},indent=2))
