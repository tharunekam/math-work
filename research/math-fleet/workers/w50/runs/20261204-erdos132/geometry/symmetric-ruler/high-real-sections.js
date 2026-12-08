'use strict';
const Z=require('./high-symbolic.js'),{real}=require('./low-projection.js'),{gcdZ}=require('../six-higher-model-nine-projection.js');
const {S,int,plus,neg,minus,times,frac,over,radical}=require('../six-higher-model-nine-real-census.js');
const {divide,dist,square}=require('../six-higher-model-one-real-intervals.js');
const nil=I=>I[0]<=0n&&I[1]>=0n,ratio=(a,b)=>b[0]>0n?divide(a,b):neg(divide(a,neg(b)));
function words(i){
 const z=Z.charts()[i],K=z.K,rows=[],polys=[],idx=new Map();
 function id(p){const key=p.join();if(!idx.has(key)){idx.set(key,polys.length);polys.push(p);}return idx.get(key);}
 const sum=(a,b)=>a.map((v,j)=>Z.add(v,b[j])),sub=(a,b)=>a.map((v,j)=>Z.sub(v,b[j])),sc=(a,p)=>a.map(v=>Z.mul(v,p));
 for(let a=0;a<8;a++)for(let b=a+1;b<8;b++)for(let c=0;c<8;c++)for(let d=0;d<8;d++)if(c!==d){
  const e=sub(sub(sum(K[a],K[b]),sum(K[c],K[d])),[Z.scale(Z.sub(Z.one,Z.sq(Z.T)),2),[],[]]),g=sub(sub(K[c],K[d]),sc(sub(K[a],K[b]),Z.T)),q=Z.cross(e,g);
  rows.push({w:[a,b,c,d],e:e.map(id),g:g.map(id),q:q.map(id)});
 }
 return {K,rows,polys};
}
function realField(root){
 const t=root.I.map(BigInt),f=root.p.map(BigInt),cache=new Map(),zeros=new Map();
 const poly=p=>{const k=p.join();if(cache.has(k))return cache.get(k);let v=int(0);for(let i=p.length-1;i>=0;i--)v=plus(times(v,t),int(p[i]));cache.set(k,v);return v;};
 function zero(p){if(!p.length)return true;if(!nil(poly(p)))return false;const k=p.join();if(!zeros.has(k)){const h=gcdZ(p,f);zeros.set(k,h.length>1&&real(h).some(x=>x.I.join()===root.I.join()));}return zeros.get(k);}
 return {t,poly,zero};
}
function finiteSections(bank,root){
 const {t,poly,zero}=realField(root),{K,rows,polys}=bank,free=[],lines=[],points=[],zs=polys.map(zero),ivals=polys.map(poly),pairs=new Map(),lineCache=new Map();
 const safeDiv=(a,b)=>{if(nil(b))throw Error('unseparated nonzero divisor');return ratio(a,b);};
 const on=(L,q)=>zero(Z.evalAt(L,q)),mergePoints=(p,q)=>zero(Z.sub(Z.mul(p[0],q[2]),Z.mul(q[0],p[2])))&&zero(Z.sub(Z.mul(p[1],q[2]),Z.mul(q[1],p[2])));
 const sameLine=(l,m)=>Z.cross(l,m).every(zero);
 function record(q,w){
  const id=q.map(z=>z.join()).join('|');let s=pairs.get(id);if(s===null)return;
  if(!s){const d=poly(q[2]),a=safeDiv(poly(q[0]),d),b=safeDiv(poly(q[1]),d);
   s=points.find(u=>over(a,u.a)&&over(b,u.b)&&mergePoints(q,u.q));
   if(!s){const L=K.map(e=>plus(poly(e[0]),plus(times(poly(e[1]),a),times(poly(e[2]),b))));
    if(L.some(v=>v[1]<=0n)){pairs.set(id,null);return;}
    const E=K.map(e=>Z.evalAt(e,q));if(E.some(zero)||E.some((p,j)=>L.slice(0,j).some((v,k)=>over(v,L[j])&&zero(Z.sub(p,E[k]))))){pairs.set(id,null);return;}
    s={a,b,q,L,words:new Map()};points.push(s);}
   pairs.set(id,s);}
  if(w)s.words.set(w.join(),w);
 }
 function line(l,w){
  const id=l.map(p=>p.join()).join('|');let v=lineCache.get(id);if(v===null)return;
  if(!v){v=lines.find(h=>sameLine(l,h.l));if(!v){const H=[[[],[],[]],...K];
   for(let j=0;j<H.length;j++)for(let k=0;k<j;k++){const h=H[j].map((p,m)=>Z.sub(p,H[k][m]));if(sameLine(l,h)){lineCache.set(id,null);return;}}
   v={l,words:new Map()};lines.push(v);}lineCache.set(id,v);}v.words.set(w.join(),w);
 }
 for(const row of rows){const {q,e,g,w}=row;if(!zs[q[2]]){record(q.map(j=>polys[j]),w);continue;}
  if(!zs[q[0]]||!zs[q[1]])continue;
  const h=!zs[e[1]]||!zs[e[2]]?e:g;if(!zs[h[1]]||!zs[h[2]]){line(h.map(k=>polys[k]),w);continue;}
  if(zs[e[0]]&&zs[g[0]])free.push(w);
 }
 for(let i=0;i<lines.length;i++)for(let j=0;j<i;j++){const q=Z.cross(lines[i].l,lines[j].l);if(!zero(q[2]))record(q);}
 const rich=[];for(const s of points){for(const w of free)s.words.set(w.join(),w);
  for(const l of lines){const v=plus(poly(l.l[0]),plus(times(poly(l.l[1]),s.a),times(poly(l.l[2]),s.b)));if(nil(v)&&on(l.l,s.q))for(const [k,w]of l.words)s.words.set(k,w);}
  if(s.words.size>=3)rich.push(s);
 }
 const strongLines=lines.filter(q=>q.words.size+free.length>=3);
 return {t,poly,zero,free,lines,strongLines,rich,count:points.length,K};
}
function gradePoint(s,A){
 const {L,q}=s,{K,zero}=A,E=K.map(v=>Z.evalAt(v,q)),d=q[2];
 const sites=[],orbits=[];
 for(const [a,b]of s.words.values()){
  // Distinct outer labels identify exactly one point modulo both sign changes.
  if(orbits.some(k=>k[0]===a&&k[1]===b))continue;
  const x=frac(minus(L[a],L[b]),4n),n=minus(frac(plus(L[a],L[b]),2n),int(1)),h=minus(n,square(x));
  if(h[1]<=0n)continue;
  if(nil(h)){const H=Z.sub(Z.scale(Z.mul(d,Z.sub(Z.add(E[a],E[b]),Z.scale(d,2))),8),Z.sq(Z.sub(E[a],E[b])));if(zero(H))continue;}
  const y=radical(h);if(!y)continue;orbits.push([a,b]);
  for(const X of [x,neg(x)])for(const Y of [y,neg(y)])sites.push([X,Y]);
 }
 if(orbits.length<3)return {orbits:orbits.length,hit:false};
 const adj=sites.map(()=>[]);for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){const D=dist(sites[i],sites[j]);adj[i][j]=L.some(z=>over(z,D));}
 function visit(v,n){if(n>=9)return true;for(let j=0;j<v.length&&n+v.length-j>=9;j++)if(visit(v.slice(j+1).filter(k=>adj[k][v[j]]),n+1))return true;return false;}
 return {orbits:orbits.length,hit:visit(sites.map((_,i)=>i),0)};
}
function batch(i,roots,lo,hi){
 const b=words(i),hits=[],lines=[],stats={points:0,rich:0,physical:0,maxOrbits:0};
 for(let j=lo;j<Math.min(hi,roots.length);j++){const A=finiteSections(b,roots[j]);if(A.free.length>=3)throw Error('two free variables');
  if(A.strongLines.length)lines.push({j,free:A.free,lines:A.strongLines.map(l=>({l:l.l.map(q=>q.map(String)),w:[...l.words.values()]}))});
  stats.points+=A.count;stats.rich+=A.rich.length;
  for(const s of A.rich){const r=gradePoint(s,A);stats.maxOrbits=Math.max(stats.maxOrbits,r.orbits);if(r.orbits>=3)stats.physical++;if(r.hit)hits.push({j,q:s.q.map(a=>a.map(String)),L:s.L.map(I=>I.map(String)),orbits:r.orbits});}
 }
 return {i,lo,hi:Math.min(hi,roots.length),stats,hits,lines};
}
module.exports={words,realField,finiteSections,gradePoint,batch};