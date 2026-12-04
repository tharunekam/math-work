P=[2,3,5,7,11,13,17,19,23,29,31,37,41]
checks=0; budget=0
for J in range(1,100):
 for i in range(31):
  N=10**27+J*137+i*113
  actual=sum(sum(m%p==0 for m in range(N-J+1,N+1)) for p in P if p<=J)
  floor=sum(N//p-(N-J)//p for p in P if p<=J)
  baseline=sum(J//p for p in P if p<=J)
  assert actual==floor>=baseline
  checks+=1
  R=sum(any(m%p==0 for m in range(N-J+1,N+1)) for p in P if p>2*J)
  total=sum(sum(m%p==0 for p in P) for m in range(N-J+1,N+1))
  assert R+baseline<=total
  budget+=1
print(f'interval count and floor checks={checks}; disjoint prime budget checks={budget}')
