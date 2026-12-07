// Check the exact unordered-pair rank-one rounding, for all graphs simultaneously.
// Matrix diagonals never enter the masks. Distinct factorizations may give one matrix.
function pop(x) {
  let n=0; while(x) {x&=x-1;++n;} return n;
}
function audit(n,q,mul) {
  const vecs=Array.from({length:q**n},(_,a)=>Array.from({length:n},(_,i)=>Math.floor(a/q**i)%q));
  const pairs=[];
  for(let i=0;i<n;++i)for(let j=i+1;j<n;++j)pairs.push([i,j]);
  const m=pairs.length, full=(1<<m)-1, outcomes=new Map(), cliques=new Set();
  for(let subset=0;subset<1<<n;++subset) {
    let mask=0;
    pairs.forEach(([i,j],k)=>{if((subset&(1<<i))&&(subset&(1<<j)))mask|=1<<k;});
    cliques.add(mask);
  }
  for(const u of vecs)for(const v of vecs) {
    let good0=0,good1=0,clique=0;
    pairs.forEach(([i,j],k)=>{
      const a=mul[u[i]][v[j]],b=mul[u[j]][v[i]],bit=1<<k;
      if(a===0&&b===0)good0|=bit;
      if(a===1&&b===1)good1|=bit;
      if(u[i]&&v[i]&&u[j]&&v[j])clique|=bit;
    });
    if((good1&~clique)!==0 || (clique&good0)!==0)throw Error('rounding destroys a correct pair');
    if(!cliques.has(clique))throw Error('rounded support');
    outcomes.set(good0*(1<<m)+good1,[good0,good1]);
  }
  const table=Array.from({length:1<<m},(_,i)=>pop(i));
  const shapes=Array.from(outcomes.values());
  for(let graph=0;graph<=full;++graph) {
    let x=m,y=m;
    for(const c of cliques)y=Math.min(y,table[c^graph]);
    for(const [g0,g1] of shapes)x=Math.min(x,m-table[(g1&graph)|(g0&(full^graph))]);
    if(x!==y)throw Error('distance mismatch');
  }
  return {vertices:n,field:q,factorizations:vecs.length**2,
          distinct_semantic_pairs:outcomes.size,graphs:full+1,clique_supports:cliques.size};
}
function finiteField(q) {
  // F4 = F2[t]/(t²+t+1), labels are binary polynomial coefficients.
  if(q===4)return [[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]];
  return Array.from({length:q},(_,i)=>Array.from({length:q},(_,j)=>i*j%q));
}
function run() {
  return [[6,2],[5,3],[4,4],[4,5],[3,7]].map(([n,q])=>audit(n,q,finiteField(q)));
}
console.log(JSON.stringify(run(),null,2));
