import json
A=[0,2,10,24,25,29,36,42,45];k=len(A);M0=k*(k-1)+1;m=(M0-1)//2;D=A[-1];g=M0-D
S={b-a for i,a in enumerate(A) for b in A[i+1:]}
assert len(S)==m and all((d in S)+(M0-d in S)==1 for d in range(1,M0))
def b(t):return 1 if t<=0 else int(t in S)
sums={A[i]+A[j]:(A[i],A[j]) for i in range(k) for j in range(i,k)}
rows=[]
for s in range(0,15):
 M=M0+2*s;ms=(M-1)//2
 C={d for d in range(1,ms+1) if d in S and M-d in S}
 H={d for d in range(1,ms+1) if d not in S and M-d not in S}
 for d in range(1,M):
  R=int(d in S)+int(M-d in S)
  assert R==1+b(d)-b(d-2*s)
 P=len(S&set(range(1,2*s+1)))
 I=sum(d-2*s in S for d in S)
 assert 2*len(C)==m-P-I
 assert all(d>=g+2*s for d in C) and all(d>=g for d in H)
 carries=[(P,sums[t+M]) for t,P in sums.items() if t+M in sums]
 good={str(w):sum(abs(P[1]-P[0])+abs(Q[1]-Q[0])<=2*w-1 for P,Q in carries) for w in [1,2,3,5,7,10] if 2*w-1<=ms}
 rows.append({'s':s,'M':M,'C':sorted(C),'H':sorted(H),'r':len(C),'prefix_P':P,'shift_I':I,'good_carries_by_w':good})
print(json.dumps({'A':A,'M0':M0,'g':g,'S':sorted(S),'rows':rows},indent=2))
