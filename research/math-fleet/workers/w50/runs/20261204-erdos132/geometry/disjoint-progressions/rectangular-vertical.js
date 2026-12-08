/* Analyze every nonbank vertical observer in the three rectangular progression frames.
   The four fresh spoke colours are explicit quadratics of the height parameter. */
'use strict';
const {nztrim,primitiveZ,gcdZ,divZ,diffZ,prodZ}=require('../six-higher-model-nine-projection.js');
const {frame}=require('./four-color-axes.js');
const add=(a,b)=>diffZ(a,b.map(x=>-x)),sc=(p,k)=>nztrim(p.map(t=>t*BigInt(k))),sq=p=>prodZ(p,p);
const fixed=n=>n?[BigInt(n)]:[];
function squarefree(q){const p=primitiveZ(q);if(p.length<=1)return p;return divZ(p,gcdZ(p,p.slice(1).map((x,i)=>BigInt(i+1)*x)));}
function unique(arr){return [...new Map(arr.filter(a=>a.length>1).map(a=>[a.join(','),a])).values()];}
function refine(p,atoms){let left=p;for(let i=0;i<atoms.length&&left.length>1;i++){
 const a=atoms[i],g=gcdZ(left,a);if(g.length<=1)continue;
 if(g.length<a.length){atoms[i]=g;atoms.push(divZ(a,g));}
 left=divZ(left,g);
 }if(left.length>1)atoms.push(left);
}
function descriptor(H,axis){
 const {P,S}=frame(0,H),D=4*S,old=[...new Set(P.flatMap(([x,y],i)=>P.slice(0,i).map(([v,w])=>(x-v)**2+S*(y-w)**2)))];
 const offsets=axis?[1,9]:[0,4];const L=old.map(fixed);
 for(const row of [0,1])for(const x of offsets)L.push(nztrim([BigInt(x+S*row*row),BigInt(-2*S*row),BigInt(S)]));
 const avoid=[...L];for(let i=0;i<L.length;i++)for(let j=0;j<i;j++)avoid.push(diffZ(L[i],L[j]));
 const forbidden=unique(avoid.map(squarefree));
 return {P,S,D,L,forbidden};
}
function allowed(f,forbidden){f=squarefree(f);for(const q of forbidden)if(f.length>1)f=divZ(f,gcdZ(f,q));return f;}
function projections(desc){
 const {P,S,D,L,forbidden}=desc,records=[];
 for(let i=0;i<8;i++)for(let j=0;j<8;j++)for(let k=0;k<8;k++){
  const X=sc(add([4n],diffZ(L[i],L[j])),S),Y=sc(add(fixed(S),diffZ(L[i],L[k])),2);
  function length(x,y){return add(sq(diffZ(X,fixed(D*x))),sc(sq(diffZ(Y,fixed(D*y))),S));}
  const groups=[[diffZ(length(0,0),sc(L[i],D*D))]];
  for(const n of [0,3,5]){const a=length(...P[n]);groups.push(L.map(l=>diffZ(a,sc(l,D*D))));}
  let pool=null;for(const row of groups){if(row.some(p=>p.length===0))continue;
   const f=unique(row.map(p=>allowed(p,forbidden)));
   pool=pool===null?f:unique(pool.flatMap(p=>f.map(q=>gcdZ(p,q))));
   if(!pool.length)break;
  }
  if(pool===null||pool.length)records.push({word:[i,j,k],X,Y,pool});
 }
 const atoms=[];for(const r of records)if(r.pool)for(const p of r.pool)refine(p,atoms);
 return {records,atoms};
}
function grade(H,axis){
 const d=descriptor(H,axis),{records,atoms}=projections(d),generic=records.filter(r=>r.pool===null).length;
 const supports=atoms.map(p=>({p:p.map(String),count:records.filter(r=>r.pool===null||r.pool.some(q=>gcdZ(p,q).length>1)).length}));
 return {H,axis,generic,records:records.length,atoms:atoms.length,survive:supports.filter(z=>z.count>=11),max:Math.max(generic,...supports.map(x=>x.count))};
}
module.exports={add,sc,sq,fixed,refine,descriptor,projections,grade};
if(require.main===module)for(const H of [1,3,4])for(const axis of [0,1])console.log(JSON.stringify(grade(H,axis)));
