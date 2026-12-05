"""Generate and independently replay a source-indexed unit-refutation sequence."""
def contradiction(rows,guard):
 assign=set(guard);cause={}
 while True:
  old=len(assign)
  for i,r in enumerate(rows,1):
   if any(v in assign for v in r):continue
   rem=[v for v in r if -v not in assign]
   if not rem:
    # Follow only earlier causes: later inferences may otherwise create cycles.
    ordered=[];seen=set()
    def go(k,until):
     if k in seen:return
     for q in rows[k-1]:
      if -q in cause:
       j,t=cause[-q]
       if t<until:go(j,t)
     seen.add(k);ordered.append(k)
    go(i,len(cause)+1)
    st=set(guard)
    for j in ordered:
     rr=rows[j-1];assert all(q not in st for q in rr)
     unknown=[q for q in rr if -q not in st]
     if j==ordered[-1]:assert not unknown
     else:assert len(unknown)==1;st.add(unknown[0])
    return ordered
   if len(rem)==1:cause[rem[0]]=(i,len(cause));assign.add(rem[0])
  if old==len(assign):raise AssertionError('no original RUP conflict')
