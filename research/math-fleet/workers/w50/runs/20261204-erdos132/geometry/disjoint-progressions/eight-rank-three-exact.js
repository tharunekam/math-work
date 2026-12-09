/* Every saturated rank-three pin Gram component is rational. Project every possible
   fixed-anchor triple along its univariate parametrization and intersect all of its
   remaining spoke conditions, splitting zero sets by characteristic-zero polynomial gcd. */
'use strict';
const {nztrim,primitiveZ,gcdZ,divZ,diffZ,prodZ}=require('../six-higher-model-nine-projection.js');
const {add,sc,sq,refine,fixed}=require('./rectangular-vertical.js'),{sf}=require('./five-height-norms.js');
const one=[1n],x=[0n,1n];
function parametrization(row,f){
 let j=[0,1].find(i=>Math.max(...f.map(t=>t[i]))===1);
 if(j===undefined)throw Error('component not rational in one variable');
 function coeff(k){const o=[];for(const a of f)if(a[j]===k){while(o.length<=a[1-j])o.push(0n);o[a[1-j]]+=BigInt(a[2]);}return nztrim(o);}
 const d=coeff(1),n=sc(coeff(0),-1),piv=row.B.map(r=>r.findIndex(v=>v)),free=[0,1,2,3,4].filter(i=>!piv.includes(i));
 const mult=row.B.reduce((s,r,i)=>s*BigInt(r[piv[i]]),1n),O=sc(d,mult),q=Array(5);
 q[free[j]]=sc(n,mult);q[free[1-j]]=prodZ(O,x);
 for(const [i,r] of row.B.entries())q[piv[i]]=sc(add(add(sc(d,r[5]),sc(n,r[free[j]])),sc(prodZ(d,x),r[free[1-j]])),-mult/BigInt(r[piv[i]]));
 return {O,q,eliminated:j};
}
function grade(row,f,explicit=null){
 const {O,q,eliminated}=explicit||parametrization(row,f),[t,c,X,Y,H]=q,delta=diffZ(prodZ(H,O),sq(X));
 const col=[O,sc(O,4),t,sc(t,4)];
 for(const s of [-1,0,1])for(const v of [-1,0,1])col.push(add(add(add(H,sc(O,s*s)),sc(t,v*v)),add(sc(X,-2*s),add(sc(Y,2*v),sc(c,-2*s*v)))));
 const L=[...new Map(col.map(v=>[v.join(),v])).values()];if(L.length!==8||L.some(p=>!p.length)||!delta.length)return {id:row.id,f,empty:true,generic:0,records:0,atoms:0,max:0,residual:[]};
 const drop=[O,delta,...L];for(let j=0;j<8;j++)for(let i=0;i<j;i++)drop.push(diffZ(L[i],L[j]));
 const remove=[...new Map(drop.map(sf).filter(v=>v.length>1).map(p=>[p.join(),p])).values()];
 const valid=p=>{p=sf(p);for(const r of remove){if(p.length<2)break;p=divZ(p,gcdZ(p,r));}return p;};
 const records=[],atoms=[];
 for(let i=0;i<8;i++)for(let j=0;j<8;j++)for(let k=0;k<8;k++){
  const R=L[i],U=L[j],Z=L[k],A=add(O,diffZ(R,U)),B=add(H,diffZ(R,Z)),
   F=diffZ(add(diffZ(prodZ(H,sq(A)),sc(prodZ(X,prodZ(A,B)),2)),prodZ(O,sq(B))),sc(prodZ(delta,R),4)),
   V=add(prodZ(c,diffZ(prodZ(H,A),prodZ(X,B))),prodZ(Y,diffZ(prodZ(O,B),prodZ(X,A))));
  const rows=[[F],L.map(l=>diffZ(diffZ(sc(add(O,R),2),U),l))];
  for(const s of [-1,1])rows.push(L.map(l=>diffZ(prodZ(delta,diffZ(add(add(Z,t),sc(Y,2*s)),l)),sc(V,s))));
  let pool=null;for(const rr of rows){if(rr.some(r=>!r.length))continue;
   const cut=rr.map(valid).filter(d=>d.length>1),reduced=pool===null?cut:pool.flatMap(p=>cut.map(q=>gcdZ(p,q))).filter(p=>p.length>1);
   pool=[...new Map(reduced.map(p=>[p.join(),p])).values()];if(!pool.length)break;
  }
  if(pool===null||pool.length)records.push({i,j,k,pool});
  if(pool)for(const p of pool)refine(p,atoms);
 }
 const generic=records.filter(r=>r.pool===null).length;
 const supports=atoms.map(a=>({p:a.map(String),capacity:records.filter(r=>r.pool===null||r.pool.some(p=>gcdZ(a,p).length>1)).length}));
 return {id:row.id,f,eliminated,generic,records:records.length,atoms:atoms.length,max:Math.max(generic,...supports.map(v=>v.capacity)),residual:supports.filter(x=>x.capacity>=11)};
}
module.exports={parametrization,grade};if(require.main===module)for(const r of require('./eight-rank-three-components.json'))for(const f of r.components)console.log(JSON.stringify(grade(r,f)));
