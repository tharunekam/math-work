'use strict';

function verify(condition, claim) {
  if (!condition) throw Error(claim);
}
function pop(x) {
  let result = 0;
  for (; x; x &= x-1) ++result;
  return result;
}
function choose(n,k) {
  if (k<0 || n<k) return 0;
  let c=1;
  for (let i=1; i<=k; ++i) c=c*(n-i+1)/i;
  return c;
}
function cube(n) {
  const size=1<<n, edges=[], lookup=new Map();
  function id(x,i) { return lookup.get(i*size+(x & ~(1<<i))); }
  for(let i=0;i<n;++i) for(let x=0;x<size;++x) if(!(x&(1<<i))) {
    lookup.set(i*size+x,edges.length);
    edges.push([x,x^(1<<i),i]);
  }
  const faces=[], incident=edges.map(()=>[]);
  for(let i=0;i<n;++i) for(let j=i+1;j<n;++j) for(let x=0;x<size;++x) {
    if(x&((1<<i)|(1<<j))) continue;
    const f=[id(x,i),id(x,j),id(x^(1<<i),j),id(x^(1<<j),i)];
    faces.push(f); for(const e of f) incident[e].push(f);
  }
  return {n,size,edges,id,faces,incident};
}
const A=[[0,1],[14,15],[5,7],[8,10],[2,6],[9,13],[3,11],[4,12]];
const B=[[4,5],[10,11],[0,2],[13,15],[3,7],[8,12],[1,9],[6,14]];
function matching(c) {
  const M=c.edges.map(()=>false), D=new Uint16Array(c.size);
  for(let w=0;w<c.size/16;++w) for(const [x,y] of pop(w)%2?B:A) {
    const i=Math.log2(x^y),a=x+16*w,b=y+16*w;
    verify(Number.isInteger(i),'base cube edge');
    M[c.id(a,i)]=true; ++D[a]; ++D[b];
  }
  verify(D.every(d=>d===1),'perfect product matching');
  for(const f of c.faces) verify(f.filter(e=>M[e]).length<=1,'two matching sides on a square');
  return M;
}
function detours(c,H,e) {
  return c.incident[e].filter(f=>f.every(j=>j===e||H[j]));
}
function rankExtension(c) {
  const {n,size,edges}=c;
  const H=edges.map(([x])=>pop(x)%2===0), G=H.slice();
  let expected=0;
  for(let k=1;k<n;k+=2) {
    expected+=Math.min(choose(n,k),choose(n,k+1));
    const upper=new Int32Array(size).fill(-1);
    function augment(x,seen) {
      for(let i=0;i<n;++i) if(!(x&(1<<i))) {
        const y=x|(1<<i);
        if(seen[y]) continue;
        seen[y]=1;
        if(upper[y]<0||augment(upper[y],seen)) {upper[y]=x; return true;}
      }
      return false;
    }
    for(let x=0;x<size;++x) if(pop(x)===k) augment(x,new Uint8Array(size));
    for(let y=0;y<size;++y) if(upper[y]>=0) G[c.id(upper[y],Math.log2(y^upper[y]))]=true;
  }
  const missing=edges.filter((_,e)=>!H[e]).length;
  verify(missing*2===edges.length,'rank base density');
  for(let e=0;e<H.length;++e) if(!H[e]) verify(!detours(c,H,e).length,'free rank vacancy');
  verify(c.faces.every(f=>!f.every(e=>G[e])),'rank extension square');
  const gained=G.filter((yes,i)=>yes&&!H[i]).length;
  verify(gained===expected && gained<=size/2,'rank maximum matching size');
  const hist=[0,0,0];
  for(let e=0;e<G.length;++e) if(!G[e]) {
    const d=detours(c,G,e).length;
    verify(d===1||d===2,'rank extension detour multiplicity'); ++hist[d];
  }
  return {H,G,rank:{free:missing,gained,oneDetour:hist[1],twoDetours:hist[2]}};
}
// Count by actually enumerating every coordinate face and testing its squares.
function faceCounts(c,H) {
  const {n,size,edges,incident}=c,missing=edges.map((_,e)=>!H[e]);
  const ds=edges.map((_,e)=>missing[e]?detours(c,H,e).length:0);
  let facesChecked=0, freeObserved=0;
  for(let m=1;m<=n;++m){
    let total=0;
    for(let S=1;S<size;++S) if(pop(S)===m) for(let u=0;u<size;++u) if(!(u&S)){
      ++facesChecked;
      const inside=e=>(S&(1<<edges[e][2]))!==0 && (edges[e][0]&~S)===u;
      for(let e=0;e<edges.length;++e) if(missing[e]&&inside(e)) {
        if(!incident[e].some(f=>f.every(inside)&&f.every(q=>q===e||H[q]))) ++total;
      }
    }
    const exact=ds.reduce((a,d,e)=>a+(missing[e]?choose(n-1-d,m-1):0),0);
    verify(total===exact,'hypergeometric free count');freeObserved+=total;
  }
  return {facesChecked,freeObserved};
}
function greedy(c,phase) {
  let x=phase>>>0;const order=c.edges.map((_,e)=>e), H=order.map(()=>false);
  for(let i=order.length-1;i;--i){
    x=(Math.imul(1664525,x)+1013904223)>>>0;
    const j=Math.floor(x/4294967296*(i+1));[order[i],order[j]]=[order[j],order[i]];
  }
  for(const e of order.slice(0,Math.floor(order.length*.7))) if(!detours(c,H,e).length)H[e]=true;
  return H;
}
function additions(c,H,M) {
  const U=c.edges.map((_,e)=>!H[e] && !detours(c,H,e).length),G=H.map((yes,e)=>yes || (U[e]&&M[e]));
  verify(c.faces.every(f=>!f.every(e=>G[e])),'simultaneous additions');
  return G.filter((v,e)=>v&&!H[e]).length;
}
const report=[];
for(let n=2;n<=9;++n){
  const c=cube(n), {H,G,rank}=rankExtension(c);
  const row={n,rank};
  if(n>=4){
    const M=matching(c);
    row.squareChecks=c.faces.length;
    row.addedOnSample=Array.from({length:16},(_,t)=>additions(c,greedy(c,197+t),M)).reduce((a,b)=>a+b,0);
    if(n===4){
      // The base matching has exactly two of eight edges in each direction.
      // Its 16 translations witness the exact weighted lower bound individually
      // for every edge indicator, hence by linearity for all nonnegative weights.
      const counts=c.edges.map(([u,v,i])=>Array.from({length:16},(_,x)=>M[c.id(u^x,i)]?1:0).reduce((a,b)=>a+b,0));
      verify(counts.every(a=>a===4),'per-edge inclusion probability');
    }
  }
  if(n<=6)row.conditional=[H,G,greedy(c,831)].map(h=>faceCounts(c,h));
  report.push(row);
}
console.log(JSON.stringify(report,null,2));
