'use strict';
const assert=require('node:assert/strict');
const {field}=require('./cyclotomic-pin-incidence.js');
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a,lcm=(a,b)=>a/gcd(a,b)*b;
function isqrt(q){if(q<0n)return null;if(q<2n)return q;let a=q,b=(q+1n)/2n;while(b<a){a=b;b=(q/b+b)/2n;}return a*a===q?a:null;}
function real(m,name,coeffs){
 const K=field(6),{F,add,sub,mul,div,zero}=K,O=F(1),Z=F(0),W=F(0,1);
 const neg=a=>sub(Z,a),conj=a=>K.fromCoefficients([a.a[0]+a.a[1],-a.a[1]],a.b);
 const sqrtRat=a=>{if(a.a[1]||a.a[0]<0n)return null;const u=isqrt(a.a[0]),v=isqrt(a.b);return u===null||v===null?null:K.fromCoefficients([u],v);};
 const sqroot=d=>{
  const Q=sqrtRat(mul(d,conj(d)));if(Q===null)return null;
  const tr=add(d,conj(d)),T=sqrtRat(add(tr,add(Q,Q)));if(T===null)return null;
  if(zero(T)){
   const s=sqrtRat(div(mul(F(-4),d),F(3)));return s===null?null:mul(s,sub(W,div(O,F(2))));
  }
  const b=div(K.fromCoefficients([d.a[1]],d.b),T),a=div(sub(T,b),F(2));return add(a,mul(b,W));
 };
 const parse=s=>{const [v,d]=s.split('/');return K.fromCoefficients(v.split(',').map(BigInt),BigInt(d));};
 const f=coeffs.map(parse);let roots=[];
 if(f.length===2)roots=[div(neg(f[0]),f[1])];
 else{assert.equal(f.length,3);const D=sub(mul(f[1],f[1]),mul(F(4),mul(f[0],f[2]))),q=sqroot(D);
  if(q===null)return {model:m,chart:name,coefficients:coeffs,unsplit:true,upper:null};
  assert(zero(sub(mul(q,q),D)));roots=[q,neg(q)].map(t=>div(sub(t,f[1]),mul(F(2),f[2])));
 }
 const slots=m===2?[0,1,2,3]:m===3?[0,1,2,4]:[0,1,3,4],pw=[O];for(let i=1;i<6;i++)pw.push(mul(pw.at(-1),W));
 const pins=[Z,...slots.map(i=>pw[i])],N=t=>mul(t,conj(t)),distance=(a,b)=>N(sub(a,b)),old=[];
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){const d=distance(pins[i],pins[j]);if(!old.some(t=>zero(sub(t,d))))old.push(d);}
 const [kind,a,b]=name.split('-'),i=Number(a),j=Number(b),rr=[];
 for(const X of roots){
  let fval=Z;for(const c of f.slice().reverse())fval=add(mul(fval,X),c);assert(zero(fval));
  const test=kind==='circle'?sub(distance(X,pins[i]),old[j]):sub(distance(X,pins[i]),distance(X,pins[j]));
  if(!zero(test)){rr.push({root:X,physical:false,upper:0});continue;}
  const S=[...pins,X],known=new Map(),labels=old.map(t=>t.toJSON());
  for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){const d=distance(S[i],S[j]);known.set(d.toJSON(),d);}
  assert.equal(known.size,7);const H=[...known.values()],hues=new Set(known.keys()),fixed=new Set(S.map(t=>t.toJSON())),bank=new Map();
  const oldSet=new Set(labels);
  const accept=t=>{const k=t.toJSON();if(fixed.has(k)||bank.has(k))return;const v=S.map(s=>distance(t,s).toJSON());
   const fresh=new Set(v.filter(q=>!hues.has(q)));if(fresh.size>1||new Set(v.slice(0,5).filter(q=>!oldSet.has(q))).size>4)return;
   bank.set(k,{t,f:fresh.size?[...fresh][0]:null});
  };
  const tri=[],norm=S.map(N);for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)for(let k=j+1;k<6;k++){
   const b=sub(S[j],S[i]),a=conj(b),d=sub(S[k],S[i]),c=conj(d),e=sub(mul(a,d),mul(b,c));if(zero(e))continue;
   const A=div(d,e),B=div(neg(b),e),r=sub(norm[j],norm[i]),s=sub(norm[k],norm[i]),origin=add(mul(A,r),mul(B,s));
   tri.push({i,j,k,A,B,origin,mask:(1<<i)|(1<<j)|(1<<k)});accept(origin);
  }
  let sets=[];for(let n=0;n<64;n++)if(n.toString(2).replaceAll('0','').length===4)sets.push(n);
  while(sets.length){const row=tri.reduce((a,t)=>{const n=sets.filter(v=>(v&t.mask)===t.mask).length;return n>a.n?{n,t}:a;},{n:0});
   assert(row.n);const t=row.t;sets=sets.filter(v=>(v&t.mask)!==t.mask);
   for(const u of H)for(const v of H)for(const w of H){
    const q=add(t.origin,add(mul(t.A,sub(u,v)),mul(t.B,sub(u,w))));if(zero(sub(distance(q,S[t.i]),u)))accept(q);
   }
  }
  const B=[...bank.values()],T=S.concat(B.map(z=>z.t)),scale=T.reduce((s,t)=>lcm(s,t.b),1n),coords=T.map(t=>t.a.map(v=>v*(scale/t.b)));
  const dn=([u,v])=>u*u+u*v+v*v,norms=coords.map(dn),groups=new Map(),addGroup=(ids,max)=>{if(ids.length>max)groups.set(max+'|'+ids.join(','),{ids,max});};
  for(let i=0;i<T.length;i++){
   const v=coords.map(([x,y],j)=>[x-coords[i][0],y-coords[i][1],norms[j]-norms[i]]);
   const det=(a,b)=>a[0]*b[1]-a[1]*b[0];
   for(let j=0;j<i;j++){
    const a=v[j];addGroup(v.flatMap((c,k)=>!det(a,c)?[k]:[]),3);
    for(let k=0;k<j;k++){const b=v[k],dd=det(a,b);if(!dd)continue;
     addGroup(v.flatMap((c,t)=>!(dd*c[2]+det(b,c)*a[2]+det(c,a)*b[2])?[t]:[]),4);
    }
   }
  }
  const G=[...groups.values()],caps=G.map(g=>g.max-g.ids.filter(t=>t<6).length);
  if(caps.some(x=>x<0)){rr.push({root:X,physical:true,flag:false,upper:0});continue;}
  const by=B.map((_,i)=>G.flatMap((g,j)=>g.ids.includes(6+i)?[j]:[]));
  const edge=B.map((a,i)=>B.slice(0,i).map(b=>{const s=distance(a.t,b.t).toJSON();return hues.has(s)?null:s;}));let best=0,bestset=[],visits=0;
  function visit(sel,tail,f,cc){visits++;if(sel.length>best){best=sel.length;bestset=sel.slice();}
   for(let k=0;k<tail.length;k++){if(sel.length+tail.length-k<=best)return;const j=tail[k];if(by[j].some(i=>!cc[i]))continue;
    const fs=new Set([f,B[j].f,...sel.map(t=>edge[j][t])].filter(z=>z!==null));if(fs.size>1)continue;
    const cap=cc.slice();for(const i of by[j])cap[i]--;
    visit([...sel,j],tail.slice(k+1),fs.size?[...fs][0]:null,cap);
   }
  }
  visit([],B.map((_,i)=>i),null,caps);
  rr.push({root:X,physical:true,bank:B.length,lineGroups:G.filter(g=>g.max===3).length,circleGroups:G.filter(g=>g.max===4).length,
   visits,possibleSaturatedSubset:bestset.map(i=>B[i].t),upper:6+best});
 }
 return {model:m,chart:name,coefficients:coeffs,roots:rr,upper:Math.max(...rr.map(q=>q.upper))};
}
module.exports={real};
