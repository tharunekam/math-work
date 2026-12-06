import assert from 'node:assert/strict';

// Compare two independent descriptions on every Boolean-labelled directed
// graph of at most four vertices, loops included. The product test finds
// equal-time, equally based return paths whose observations may disagree.
// The phase test propagates all paths in each recurrent component at all
// residues of a shortest positive return length.
function closure(adjacency,n) {
  const reach=adjacency.map((mask,i)=>mask|(1<<i));
  for(let k=0;k<n;k++)for(let i=0;i<n;i++)
    if(reach[i]&(1<<k))reach[i]|=reach[k];
  return reach;
}
function bits(mask,n) {
  const out=[];
  for(let j=0;j<n;j++)if(mask&(1<<j))out.push(j);
  return out;
}
function constraints(n,graph) {
  const adj=Array.from({length:n},(_,i)=>(graph>>(n*i))&((1<<n)-1));
  const successors=adj.map(r=>bits(r,n));
  const reach=closure(adj,n);
  const sq=[];
  for(let a=0;a<n;a++)for(let b=0;b<n;b++) {
    let to=0;
    for(const x of successors[a])for(const y of successors[b])to|=1<<(x*n+y);
    sq.push(to);
  }
  const pairs=closure(sq,n*n);
  let synchronized=0,phasePairs=0;
  const used=new Set();
  for(let v=0;v<n;v++) {
    const diagonal=v*n+v;
    for(let a=0;a<n;a++)for(let b=a+1;b<n;b++) {
      const dest=a*n+b;
      if((pairs[diagonal]&(1<<dest)) && (pairs[dest]&(1<<diagonal)))
        synchronized|=1<<dest;
    }
    const component=bits(reach[v],n).filter(w=>reach[w]&(1<<v));
    if(used.has(v))continue;
    component.forEach(w=>used.add(w));
    if(component.length===1 && !(adj[v]&(1<<v)))continue;
    const allowed=new Set(component);
    let now=1<<v, p=0;
    do {
      let next=0;
      for(const w of bits(now,n))for(const u of successors[w])if(allowed.has(u))next|=1<<u;
      now=next;p++;
      assert.ok(p<=component.length);
    } while(!(now&(1<<v)));
    const phase=Array(p).fill(0), stack=[[v,0]];
    while(stack.length) {
      const [w,i]=stack.pop();
      if(phase[i]&(1<<w))continue;
      phase[i]|=1<<w;
      for(const u of successors[w])if(allowed.has(u))stack.push([u,(i+1)%p]);
    }
    for(const mask of phase)
      for(const a of bits(mask,n))for(const b of bits(mask,n))if(a<b)phasePairs|=1<<(a*n+b);
  }
  return [synchronized,phasePairs];
}
const results=[];
for(let n=1;n<=4;n++) {
  let fork=0,clock=0,marked=0;
  for(let graph=0;graph<2**(n*n);graph++) {
    const [product,phases]=constraints(n,graph);
    for(let label=0;label<2**n;label++) {
      let different=0;
      for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)
        if(((label>>a)^(label>>b))&1)different|=1<<(a*n+b);
      const split=(product&different)!==0;
      const allSmall=(phases&different)===0;
      assert.equal(split,!allSmall);
      if(split)fork++; else clock++;
      marked++;
    }
  }
  results.push({n,graphs:2**(n*n),labelled:marked,split:fork,coherent:clock});
}
console.log(JSON.stringify(results));
