'use strict';
const R=require('./rational-observers.js'),{real}=require('./low-projection.js');
const {S,int,plus,neg,minus,times,over,radical}=require('../six-higher-model-nine-real-census.js'),{divide,dist}=require('../six-higher-model-one-real-intervals.js'),{gcdZ}=require('../six-higher-model-nine-projection.js');
const zero=I=>I[0]<=0n&&I[1]>=0n,union=(a,b)=>[...new Set([...a,...b])].sort((u,v)=>u-v),sub=(a,b)=>a.every(x=>b.includes(x));
function observe(root,rows){
 const T=root.I.map(BigInt),f=root.p.map(BigInt),memo=new Map(),zeros=new Map();
 function poly(p){let y=int(0);for(let i=p.length-1;i>=0;i--)y=plus(times(y,T),int(p[i]));return y;}
 function val(p){const k=R.key(p);if(memo.has(k))return memo.get(k);const a=poly(p[0]),b=poly(p[1]);
  if(zero(b))throw Error('cannot certify rational denominator');const v=b[0]>0n?divide(a,b):neg(divide(a,neg(b)));memo.set(k,v);return v;}
 function vanishes(p){if(!p[0].length)return true;if(!zero(val(p)))return false;const k=p[0].join();if(!zeros.has(k)){
  const g=gcdZ(p[0],f);zeros.set(k,g.length>1&&real(g).some(t=>t.I.join()===root.I.join()));}return zeros.get(k);}
 const labels=[],lookup=new Map();function tag(a){const k=R.key(a);if(lookup.has(k))return lookup.get(k);const v=val(a);let j=labels.findIndex(l=>over(l.v,v)&&vanishes(R.sub(a,l.a)));
  if(j<0){j=labels.length;labels.push({a,v});}lookup.set(k,j);return j;}
 const K=R.old.map(tag);if(new Set(K).size!==4)throw Error('old collision escaped');
 const points=[];for(const a of rows){let x=val(a.x),h=val(a.h);if(h[1]<=0n||vanishes(a.x)||vanishes(a.h))continue;
  if(points.some(q=>over(h,q.h)&&vanishes(R.sub(q.a.h,a.h))&&(vanishes(R.sub(q.a.x,a.x))||vanishes(R.plus(q.a.x,a.x)))))continue;
  const y=radical(h);if(!y)continue;const v=a.values.map(tag),e=[...new Set(v.filter(x=>!K.includes(x)))];
  points.push({a,x,h,y,e});
 }
 return {T,K,labels,points};
}
function relaxed(r){
 const {labels,points,K}=r,C=labels.map(v=>({I:v.v})),sites=[];
 for(const [orbit,p]of points.entries())for(const x of [p.x,neg(p.x)])for(const y of [p.y,neg(p.y)])sites.push({p:[x,y],orbit});
 const pair=sites.map(()=>[]);for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){const id=C.length;C.push({I:dist(sites[i].p,sites[j].p)});pair[i][j]=id;}
 const order=C.map((_,i)=>i).sort((a,b)=>C[a].I[0]<C[b].I[0]?-1:C[a].I[0]>C[b].I[0]?1:0),col=[];let last=null,group=-1;
 for(const i of order){const [lo,hi]=C[i].I;if(last===null||lo>last){group++;last=hi;}else if(hi>last)last=hi;col[i]=group;}
 const seed=K.map(k=>col[k]),extra=points.map(p=>union([],p.e.map(k=>col[k]).filter(a=>!seed.includes(a)))),palettes=new Map([['',[]]]);
 for(const E of extra){for(const A of [...palettes.values()]){const B=union(A,E);if(B.length<=4)palettes.set(B.join(),B);}}
 const hits=[];
 for(const E of palettes.values()){const active=points.map((_,i)=>i).filter(i=>sub(extra[i],E));if(active.length<3)continue;
  const initial=new Set([...seed,...E]),pool=sites.map((_,i)=>i).filter(i=>active.includes(sites[i].orbit));let found=false;
  function visit(sel,bank,palette){
   if(sel.length>=9){found=true;return;}
   for(let j=0;!found&&j<bank.length&&sel.length+bank.length-j>=9;j++){const v=bank[j],next=new Set(palette);
    for(const p of sel)next.add(col[pair[v][p]]);if(next.size>8)continue;
    const tail=bank.slice(j+1).filter(w=>new Set([...next,...sel.map(p=>col[pair[w][p]]),col[pair[w][v]]]).size<=8);
    visit([...sel,v],tail,next);
   }}
  visit([],pool,initial);if(found)hits.push({E,active});
 }
 return {orbits:points.length,hits};
}
function gradeRoots(roots,start,count){const rows=R.lowBank(),out=[];for(let i=start;i<Math.min(start+count,roots.length);i++){const x=relaxed(observe(roots[i],rows));if(x.hits.length)out.push({i,root:roots[i],orbits:x.orbits,patterns:x.hits.length});}return {start,end:Math.min(start+count,roots.length),out};}
module.exports={observe,relaxed,gradeRoots};