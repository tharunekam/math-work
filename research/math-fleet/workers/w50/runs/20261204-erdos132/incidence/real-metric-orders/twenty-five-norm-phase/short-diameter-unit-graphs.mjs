function restricted(n,target){
 const outside=n-3,ps=[];for(let i=0;i<outside;i++)for(let j=0;j<i;j++)ps.push([i+3,j+3]);
 const count=x=>{let c=0;while(x){x&=x-1;c++;}return c;};
 const reps=new Map();let total=0;
 function key(G){
  let perm=[],taken=new Set(),best="";function next(){if(perm.length===n){
   let word="";for(let i=0;i<n;i++)for(let j=0;j<i;j++)word+=G[perm[i]]>>perm[j]&1;
   if(!best||word<best)best=word;return;}
   const i=perm.length;for(let g=i<3?0:3;g<(i<3?3:n);g++)if(!taken.has(g)){
    taken.add(g);perm.push(g);next();perm.pop();taken.delete(g);}
  }next();return best;
 }
 for(let d=0;d<4**outside;d++){
  const Gbase=Array(n).fill(0);let ec=0;const link=(G,a,b)=>{G[a]|=1<<b;G[b]|=1<<a;};link(Gbase,0,1);link(Gbase,0,2);link(Gbase,1,2);
  for(let i=0;i<outside;i++){const v=(d>>(2*i))&3;if(v<3){link(Gbase,v,i+3);ec++;}}
  for(let e=0;e<1<<ps.length;e++){
   if(3+ec+count(e)<target)continue;const G=[...Gbase];
   for(let j=0;j<ps.length;j++)if(e&(1<<j))link(G,...ps[j]);
   let ok=true,tris=[];for(let i=0;i<n;i++)for(let j=0;j<i;j++){
    const common=G[i]&G[j];if(count(common)>2||G[i]>>j&1&&count(common)>1)ok=false;
    if(G[i]>>j&1)for(let k=0;k<j;k++)if(common>>k&1)tris.push((1<<i)|(1<<j)|(1<<k));
   }
   if(!ok)continue;
   // A triangular prism of six unit edges in its two triangles and three matched links
   // is a unit translate in three parallelograms, hence has diameter at least sqrt(2+sqrt(3)).
   for(const a of tris)for(const b of tris)if(!(a&b)){let links=0;for(let i=0;i<n;i++)if(a>>i&1)links+=count(G[i]&b);if(links>=3)ok=false;}
   if(!ok)continue;
   total++;const id=key(G);if(!reps.has(id))reps.set(id,G);
  }
 }
 return {n,target,total,examples:[...reps.values()]};
}
// Elements [a,b] represent a+b*omega with omega²=omega−1. Every integer operation stays exact.
const bounded=a=>{if(a.some(x=>!Number.isSafeInteger(x)||Math.abs(x)>1000000))throw Error("arithmetic range");return a;};
const add=(a,b)=>bounded([a[0]+b[0],a[1]+b[1]]),neg=a=>[-a[0],-a[1]],sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>bounded([a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]+a[1]*b[1]]);
const nz=a=>!!(a[0]||a[1]),norm=a=>a[0]*a[0]+a[0]*a[1]+a[1]*a[1];
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const omega=[0,1],conj=a=>[a[0]+a[1],-a[1]],ONE=[1,0],ZERO=[0,0];
function system(G,signs){
 const n=G.length,rows=[];
 function eq(cols){const r=Array.from({length:n+1},()=>[0,0]);for(const [i,v] of cols)r[i]=add(r[i],v);rows.push(r);}
 eq([[0,ONE]]);eq([[1,ONE],[n,[-1,0]]]);
 const tris=[];for(let i=0;i<n;i++)for(let j=0;j<i;j++){
  const common=[];for(let k=0;k<n;k++)if((G[i]&G[j])>>k&1)common.push(k);
  if(common.length===2){const [a,b]=common;eq([[i,ONE],[j,ONE],[a,[-1,0]],[b,[-1,0]]]);}
  if(G[i]>>j&1)for(const k of common)if(k<j)tris.push([k,j,i]);
 }
 for(let h=0;h<tris.length;h++){const [a,b,c]=tris[h],w=signs>>h&1?conj(omega):omega;eq([[c,ONE],[a,sub(w,ONE)],[b,neg(w)]]);}
 const reduce=row=>{const common=row.flat().reduce((d,x)=>gcd(d,x),0);return common?row.map(([a,b])=>[a/common,b/common]):row;};
 let pivot=0;
 for(let i=0;i<=n&&pivot<rows.length;i++){let j=pivot;while(j<rows.length&&!nz(rows[j][i]))j++;if(j===rows.length)continue;
  [rows[pivot],rows[j]]=[rows[j],rows[pivot]];const head=rows[pivot];for(let k=0;k<rows.length;k++)if(k!==pivot&&nz(rows[k][i])){
   const w=rows[k][i];rows[k]=reduce(rows[k].map((v,l)=>sub(mul(v,head[i]),mul(w,head[l]))));
  }pivot++;
 }
 const independent=rows.slice(0,pivot);if(independent.some(r=>r.slice(0,n).every(v=>!nz(v))&&nz(r[n])))return {why:"inconsistent"};
 const M=independent.map(r=>{const i=r.findIndex(nz),den=norm(r[i]),vec=r.map(v=>mul(v,conj(r[i])));return {i,vec,den};});
 const free=Array.from({length:n},(_,i)=>i).filter(i=>!M.some(v=>v.i===i));
 const coord=Array.from({length:n},(_,i)=>{const p=M.find(q=>q.i===i);return p?{v:[...free,n].map(k=>neg(p.vec[k])),d:p.den}:{v:[...free,n].map(k=>i===k?ONE:ZERO),d:1};});
 const vectors=[];for(let i=0;i<n;i++)for(let j=0;j<i;j++){
  const a=coord[i],b=coord[j],d=a.d*b.d;
  if(!Number.isSafeInteger(3*d*d))throw Error("denominator range");
  const v=a.v.map((w,k)=>sub(mul(w,[b.d,0]),mul(b.v[k],[a.d,0]))),edge=!!(G[i]>>j&1);
  if(v.slice(0,-1).every(w=>!nz(w))){const q=norm(v.at(-1));if(q===0||q>=3*d*d||edge&&q!==d*d)return {why:"fixed distance"};}
  if(edge)vectors.push([v,d]);
 }
 return {why:"open",free,coord,vectors,tris};
}
function triangleFree(n,target) {
 for(let e=target;e<=n*(n-1)/2;e++){
  const a=Math.floor(2*e/n),b=2*e-a*n;
  const forks=(n-b)*a*(a-1)/2+b*(a+1)*a/2,cap=n*(n-1)-2*e;
  if(forks>cap)continue;
  // At equality every nonadjacent pair has exactly two common neighbors
  // and all vertex degrees are the two consecutive values a,a+1.
  if(forks===cap&&b&&(a+1)*(a-1)>2*(n-1-(a+1)))continue;
  // Mantel's simple degree bound covers the order-four case.
  if(e>Math.floor(n*n/4))continue;
  throw Error("unhandled triangle-free graph at "+n+" and "+e);
 }
}
function checkOpen(g) {
 if(g.free.length!==1)throw Error("extra freedom");
 if(!g.vectors.some(([[u,v],d])=>norm(u)===d*d&&!nz(v)))throw Error("free parameter need not have unit length");
 const phases=new Set();
 for(let i=0;i<g.coord.length;i++)for(let j=0;j<i;j++){
  const a=g.coord[i],b=g.coord[j],d=a.d*b.d;
  const [u,v]=a.v.map((w,k)=>sub(mul(w,[b.d,0]),mul(b.v[k],[a.d,0])));
  if(norm(u)===d*d&&norm(v)===d*d)phases.add(mul(u,conj(v)).map(x=>x/(d*d)).join());
 }
 if(["1,0","0,1","-1,1","-1,0","0,-1","1,-1"].some(w=>!phases.has(w)))throw Error("missing phase");
}
const results=[];
for(const [n,target] of [[4,5],[5,7],[6,9],[7,11],[8,13]]){
 triangleFree(n,target);
 const data=restricted(n,target),reasons={};
 for(const G of data.examples){
  let triangles=0;
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(G[i]>>j&1)
   for(let k=0;k<j;k++)if((G[i]&G[j])>>k&1)triangles++;
  for(let s=0;s<1<<(triangles-1);s++){
   const q=system(G,2*s);if(q.why==="open")checkOpen(q);
   const why=q.why==="open"?"six equally spaced phases":q.why;
   reasons[why]=(reasons[why]||0)+1;
  }
 }
 results.push({n,upper:target-1,labelled:data.total,anchoredClasses:data.examples.length,reasons});
}
console.log(JSON.stringify(results,null,2));
