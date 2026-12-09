// Preserve the original enumeration order, including its first minimizing
// row permutation. At depth d, each column still needs r incidences in a
// given color class. Putting them in the lowest r available bits gives a
// lower bound on that column in every completion of this prefix.
function canonicalLargeOrbit(blocks, supports, incidence, groups) {
  const n=incidence.length;
  const offsets=[0];
  for (const group of groups) offsets.push(offsets.at(-1)+group.length);
  const later=Array.from({length:groups.length+1},()=>Array(n).fill(0));
  const needed=groups.map(group=>{
    const rowSet=new Set(group);
    return incidence.map(edges=>edges.filter(e=>rowSet.has(e)).length);
  });
  for (let g=groups.length-1;g>=0;g--)
    for (let v=0;v<n;v++)
      later[g][v]=later[g+1][v]+(((1<<needed[g][v])-1)<<offsets[g]);
  const prefix=Array(n).fill(0), tuple=[];
  let best=null, selected=null;
  function visit(g,left) {
    const depth=tuple.length;
    if (g===groups.length) {
      const key=prefix.slice().sort((a,b)=>a-b);
      if (best===null || less(key,best)) {
        best=key;
        selected=tuple.slice();
      }
      return;
    }
    if (left.length===0) {
      visit(g+1,groups[g+1]??[]);
      return;
    }
    if (best!==null) {
      const lower=prefix.map((p,v)=>p+(((1<<needed[g][v])-1)<<depth)+later[g+1][v]);
      lower.sort((a,b)=>a-b);
      // Sorting preserves componentwise bounds. Equality cannot displace
      // an earlier minimizing tuple under the original strict comparison.
      if (!less(lower,best)) return;
    }
    const bit=1<<depth;
    for (let j=0;j<left.length;j++) {
      const line=left[j];
      tuple.push(line);
      for (const v of supports[line]) {prefix[v]+=bit;needed[g][v]--;}
      visit(g,left.filter((_,i)=>i!==j));
      for (const v of supports[line]) {prefix[v]-=bit;needed[g][v]++;}
      tuple.pop();
    }
  }
  function less(a,b) {
    for (let i=0;i<a.length;i++) if (a[i]!==b[i]) return a[i]<b[i];
    return false;
  }
  visit(0,groups[0]);
  const model=selected.map((_,i)=>best.reduce((m,sig,v)=>m|(((sig>>i)&1)<<v),0));
  return [String.fromCharCode(...best),model,selected.map(i=>blocks[i])];
}
