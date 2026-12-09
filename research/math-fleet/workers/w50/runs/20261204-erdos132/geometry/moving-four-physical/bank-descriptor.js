'use strict';
const {functionField}=require('./function-field.js');
function descriptor(model,M,sample){
 const K=functionField(M.torsion,sample),{P,F,add,sub,mul,div,zero,tp}=K,Z=F(0),O=F(1),w=new Array(M.torsion);
 w[0]=O;for(let i=1;i<w.length;i++)w[i]=mul(w[i-1],F(0,1));
 const pts=[[Z,Z],...M.pins.map(([a,b])=>[mul(tp(a),w[b]),mul(tp(-a),w[(M.torsion-b)%M.torsion])])];
 const N=pts.map(([x,y])=>mul(x,y)),hues=[],pairs=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){
  const H=mul(sub(pts[i][0],pts[j][0]),sub(pts[i][1],pts[j][1]));if(zero(H))throw Error('coincident pins');
  if(hues.every(h=>!zero(sub(h,H))))hues.push(H);pairs.push([i,j]);
 }
 if(hues.length!==4)throw Error('unexpected marked palette');
 const line=(i,j,h)=>{const a=sub(pts[j][1],pts[i][1]);return [div(sub(pts[j][0],pts[i][0]),a),div(add(sub(N[j],N[i]),h),a)];};
 const axes=new Map(),C=[],fixed=pts.slice();for(const [i,j] of pairs){
  const a=line(i,j,Z),key=a.map(t=>t.toJSON()).join(' ; ');if(!axes.has(key))axes.set(key,{l:a,pairs:[]});axes.get(key).pairs.push([i,j]);
  for(const d of hues)for(const e of hues)C.push([i,d,...line(i,j,sub(d,e))]);
 }
 const lines=[...axes.values()];for(const L of lines)for(let i=0;i<5;i++)for(const d of hues)C.push([i,d,...L.l]);
 for(let i=0;i<lines.length;i++)for(let j=0;j<i;j++){
  const [b,c]=lines[i].l,[d,e]=lines[j].l;if(zero(sub(b,d))){zero(sub(c,e));continue;}
  const y=div(sub(c,e),sub(b,d));fixed.push([sub(c,mul(b,y)),y]);
 }
 const coords=new Map(),hueset=new Map(),neg=q=>sub(Z,q),record=(m,a)=>m.set(a.map(t=>t.toJSON()).join(' ; '),a);
 for(const q of fixed){for(const t of q)record(coords,[neg(t),O]);for(const p of pts)record(hueset,[neg(mul(sub(p[0],q[0]),sub(p[1],q[1]))),O]);}
 for(const [i,r,b,c] of C){
  const [u,v]=pts[i],A=add(sub(c,mul(b,v)),u),f=sub(mul(u,sub(mul(b,v),c)),mul(b,r));
  record(coords,[neg(f),neg(A),O]);record(coords,[div(add(mul(sub(c,u),v),r),b),neg(div(add(sub(c,u),mul(b,v)),b)),O]);
  for(const [s,t] of pts){
   const alpha=div(sub(u,s),b),U=add(add(r,mul(alpha,c)),sub(mul(s,t),mul(u,v))),V=sub(sub(v,t),alpha);
   if(zero(V))record(hueset,[neg(U),O]);else{const av=mul(A,V);record(hueset,[sub(add(mul(U,U),mul(av,U)),mul(f,mul(V,V))),neg(add(add(U,U),av)),O]);}
  }
 }
 return {model,K,pins:pts,weak:lines.filter(a=>a.pairs.length>1),coordinates:[...coords.values()],spokePolynomials:[...hueset.values()]};
}
module.exports={descriptor};
