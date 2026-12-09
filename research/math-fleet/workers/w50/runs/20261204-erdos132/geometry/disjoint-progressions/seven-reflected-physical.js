/* Fixed-anchor observers for every exceptional specialization, including a shared eighth
   distance calibrated by either complete three-term progression. */
'use strict';
const {nztrim,primitiveZ,gcdZ,divZ,diffZ,prodZ}=require('../six-higher-model-nine-projection.js');
const {add,sc,sq,refine}=require('./rectangular-vertical.js'),{sf}=require('./five-height-norms.js');
const {charts}=require('./seven-reflected-curves.js');
function descriptor(ch){
 const d=nztrim(ch.d.map(BigInt)),K=BigInt(ch.K),J=nztrim(ch.J.map(BigInt)),O=add([K],J),C=diffZ([K],J),X=sc(d,K),H=sc(sq(d),K);
 if(!J.length||J.length===1&&J[0]<=0n)return null;
 return {O,q:[O,C,X,X,H]};
}
function palettes(desc){
 const {O,q:[t,c,X,Y,H]}=desc,col=[O,sc(O,4),t,sc(t,4)];
 for(const s of [-1,0,1])for(const v of [-1,0,1])col.push(add(add(add(H,sc(O,s*s)),sc(t,v*v)),add(sc(X,-2*s),add(sc(Y,2*v),sc(c,-2*s*v)))));
 const old=[...new Map(col.map(v=>[v.join(),v])).values()];if(old.length!==7||old.some(v=>!v.length))return [];
 const palettes=[old.map(v=>sc(v,2))],fresh=new Map();
 // Store twice the extra colour, with twice the old common denominator.
 for(const b of old)for(const c of old){
  for(const f of [sc(add(sc(O,2),diffZ(sc(b,2),c)),2),sc(add(O,b),2),diffZ(add(b,c),sc(O,2)),sc(diffZ(c,sc(O,2)),2)])fresh.set(f.join(),f);
 }
 for(const f of fresh.values())if(f.length&&!palettes[0].some(r=>r.join()===f.join()))palettes.push([...palettes[0],f]);
 return palettes;
}
function project(desc,L){
 const O=sc(desc.O,2),[t,c,X,Y,H]=desc.q.map(v=>sc(v,2)),delta=diffZ(prodZ(H,O),sq(X)),sign=(a,b)=>a.join()===b.join();
 const drop=[O,delta,...L];for(let i=0;i<L.length;i++)for(let j=0;j<i;j++)drop.push(diffZ(L[i],L[j]));
 if(drop.some(p=>!p.length))return {generic:0,records:0,atoms:0,max:0,residual:[]};
 const remove=[...new Map(drop.map(sf).filter(a=>a.length>1).map(p=>[p.join(),p])).values()],canon=new Map(),strip=new Map(),memo=new Map();
 const prim=p=>{const k=p.join();if(!canon.has(k))canon.set(k,primitiveZ(p));return canon.get(k);};
 const clean=p=>{const k=p.join();if(!strip.has(k)){let q=sf(p);for(const r of remove)if(q.length>1)q=divZ(q,gcdZ(q,r));strip.set(k,q);}return strip.get(k);};
 const meet=(p,q)=>{if(!q.length)return p;const k=p.join()+'|'+q.join();if(!memo.has(k))memo.set(k,gcdZ(p,q));return memo.get(k);};
 const rec=[],atoms=[];let generic=0;
 for(const R of L)for(const U of L)for(const Z of L){
  const A=add(O,diffZ(R,U)),B=add(H,diffZ(R,Z)),F=prim(diffZ(add(diffZ(prodZ(H,sq(A)),sc(prodZ(X,prodZ(A,B)),2)),prodZ(O,sq(B))),sc(prodZ(delta,R),4)));
  let pool=F.length?[clean(F)].filter(p=>p.length>1):null;if(pool&&!pool.length)continue;
  function impose(vals){
   if(vals.some(v=>!v.length))return;
   const out=new Map();for(const r of vals){const v=prim(r);if(v.length<2)continue;
    if(pool===null){const g=clean(v);if(g.length>1)out.set(g.join(),g);}else for(const p of pool){const g=meet(p,v);if(g.length>1)out.set(g.join(),g);}}
   pool=[...out.values()];
  }
  impose(L.map(l=>diffZ(diffZ(sc(add(O,R),2),U),l)));if(pool&&!pool.length)continue;
  const V=add(prodZ(c,diffZ(prodZ(H,A),prodZ(X,B))),prodZ(Y,diffZ(prodZ(O,B),prodZ(X,A))));
  for(const s of [-1,1]){impose(L.map(l=>diffZ(prodZ(delta,diffZ(add(add(Z,t),sc(Y,2*s)),l)),sc(V,s))));if(pool&&!pool.length)break;}
  if(pool===null)generic++;else if(pool.length){rec.push(pool);for(const p of pool)refine(p,atoms);}
 }
 const support=atoms.map(p=>[p.map(String),generic+rec.filter(r=>r.some(a=>meet(p,a).length>1)).length]);
 return {generic,records:generic+rec.length,atoms:atoms.length,max:Math.max(generic,...support.map(a=>a[1])),residual:support.filter(r=>r[1]>=11)};
}
function grade(i){const ch=charts()[i],desc=descriptor(ch);if(!desc)return {i,empty:true};const A=palettes(desc);return {i,ch,palettes:A.length,rows:A.map((L,j)=>({fresh:j?L.at(-1).map(String):null,...project(desc,L)}))};}
module.exports={descriptor,palettes,project,grade};if(require.main===module)for(let i=0;i<charts().length;i++)console.log(JSON.stringify(grade(i)));
