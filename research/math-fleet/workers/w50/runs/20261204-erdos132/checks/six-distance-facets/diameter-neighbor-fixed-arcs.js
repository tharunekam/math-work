'use strict';
function neighbors(assert,qs){
 function cyclotomic(n){
   let f=Array(n+1).fill(0n);f[0]=-1n;f[n]=1n;
   for(let d=1;d<n;d++)if(n%d===0){const g=cyclotomic(d),q=Array(f.length-g.length+1).fill(0n);for(let j=q.length-1;j>=0;j--){q[j]=f[j+g.length-1];for(let i=0;i<g.length;i++)f[i+j]-=q[j]*g[i];}assert(f.every(c=>c===0n));f=q;}return f;
 }

 function grade(q,I){
  const m=6*I.at(-1);
  const phi=cyclotomic(m),d=phi.length-1,zero=Array(d).fill(0n),one=zero.map((_,i)=>BigInt(i===0));
  const add=(a,b)=>a.map((c,i)=>c+b[i]),sub=(a,b)=>a.map((c,i)=>c-b[i]),same=(a,b)=>a.every((c,i)=>c===b[i]),key=a=>a.join(',');
  function mul(a,b){const c=Array(2*d-1).fill(0n);for(let i=0;i<d;i++)for(let j=0;j<d;j++)c[i+j]+=a[i]*b[j];for(let k=c.length-1;k>=d;k--)if(c[k]){for(let i=0;i<d;i++)c[k-d+i]-=c[k]*phi[i];}return c.slice(0,d);}
  const z=zero.map((_,i)=>BigInt(i===1)),U=[one];for(let i=1;i<m;i++)U.push(mul(U[i-1],z));assert(same(mul(U.at(-1),z),one));

  const two=add(one,one),neg=i=>(m-i)%m,ord=new Set();for(const i of I)for(const j of I)if(i>j)ord.add(i-j);
  const old=[...ord].sort((a,b)=>a-b).map(h=>sub(sub(two,U[h]),U[neg(h)]));assert(old.some(a=>same(a,one)));
  assert(old.length===q||old.length===q-1);
  const V=[];let tested=0;
  for(let t=0;t<5;t++)for(let v=t+1;v<5;v++)for(let w=v+1;w<5;w++){
    const i=I[t],j=I[v],k=I[w],a=sub(U[neg(j)],U[neg(i)]),b=sub(U[j],U[i]),c=sub(U[neg(k)],U[neg(i)]),h=sub(U[k],U[i]),D=sub(mul(a,h),mul(b,c)),D2=mul(D,D);
    assert(!same(D,zero));const P=U.map(x=>mul(x,D)),K=new Set(old.map(r=>key(mul(r,D2))));
    for(const x of old)for(const y of old)for(const z of old){
      tested++;const dx=sub(x,y),dz=sub(x,z),X=sub(mul(dx,h),mul(b,dz)),Y=sub(mul(a,dz),mul(dx,c));
      const sp=j=>mul(sub(X,P[j]),sub(Y,P[neg(j)]));
      if(!same(sp(i),mul(x,D2))||same(X,zero)||I.some(j=>same(P[j],X)))continue;
      const extra=new Set(),record=b=>{if(!K.has(key(b)))extra.add(key(b));};
      record(mul(X,Y));for(const l of I)record(sp(l));if(old.length+extra.size>q)continue;
      if(V.some(v=>same(mul(X,v.D),mul(v.X,D))))continue;
      V.push({X,Y,D,D2,extra:[...extra],onUnit:same(mul(X,Y),D2),freshRad:!K.has(key(mul(X,Y)))});
    }
  }
  // The count of individual candidates alone gives an upper bound.
  return {q,I,old:old.length,orderedTriples:tested,additional:V.length,onUnit:V.filter(v=>v.onUnit).length,freshRad:V.filter(v=>v.freshRad).length,totalUpper:I.length+1+V.length};
 }
 const rows=[];for(const r of qs){
  const q=r.q,ap=Array.from({length:q},(_,i)=>i),more=[...ap,q];
  for(const I of [ap,more,...r.shapes.map(a=>a.split(',').map(Number))])rows.push(grade(q,I));
 }
 return rows;
}

const assert=require('node:assert/strict'),fs=require('node:fs');
const qs=JSON.parse(fs.readFileSync(require('node:path').join(__dirname,'diameter-neighbor-angular-rulers.json'),'utf8')).filter(r=>r.q>=5&&r.q<=8);
const results=neighbors(assert,qs);
assert(results.every(r=>r.onUnit===r.additional&&r.freshRad===0));
assert(results.filter(r=>r.I.length>r.q).every(r=>r.additional===0));
console.log(JSON.stringify(results,null,2));
