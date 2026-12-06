"use strict";
const fs=require("fs");
function review(rows){
 const abs=x=>x<0n?-x:x, gcd=(a,b)=>{while(b){const c=a%b;a=b;b=c}return abs(a)},canon=xs=>{let d=xs.reduce(gcd,0n);if(!d)return xs;if(xs.find(x=>x)!==undefined&&xs.find(x=>x)<0n)d=-d;return xs.map(x=>x/d)}, normPoint=(x,y,h)=>{let g=gcd(gcd(x,y),h);return h<0n?[-x/g,-y/g,-h/g]:[x/g,y/g,h/g]}, sq=p=>p[0]*p[0]+p[1]*p[1];
 const sqrt=n=>{if(n<0n)throw Error("negative");if(n===0n)return 0n;let k=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){let t=(k+n/k)>>1n;if(t>=k)return k;k=t}};
 function scope(row){
  const A=row.A.map(p=>p.map(BigInt)),B=row.B.map(p=>p.map(BigInt)),n=A.length, dictionary=new Map;
  for(const [X,Y] of [[A,B],[B,A]]) for(const a of X)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
   const u=[Y[i][0]-a[0],Y[i][1]-a[1]],v=[Y[j][0]-a[0],Y[j][1]-a[1]],r=sq(u),s=sq(v),Q=s-r,L=2n*(r*v[0]-s*u[0]),M=2n*(r*v[1]-s*u[1]);
   const f=canon([Q,L-2n*Q*a[0],M-2n*Q*a[1],Q*sq(a)-L*a[0]-M*a[1]]);
   const k=f.join();let v0=dictionary.get(k);if(v0)v0.w++;else dictionary.set(k,{f,w:1});
  }
  const curves=[...dictionary.values()], circles=curves.filter(c=>c.f[0]),lines=curves.filter(c=>!c.f[0]),forbidden=new Set([...A,...B].map(p=>[...p,1n].join()));
  let max=Math.max(...curves.map(c=>c.w),lines.reduce((s,c)=>s+c.w,0)), rationalCandidates=0,irrationalAxes=0;
  for(const anchor of circles){
   const [q,b,c,d]=anchor.f,rad=b*b+c*c-4n*q*d, candidates=new Map,axes=new Map;
   for(const other of curves){
    if(anchor===other)continue;
    const [r,e,f,g]=other.f;
    let L=canon(r===0n?[e,f,g]:[q*e-r*b,q*f-r*c,q*g-r*d]);
    const [l,m,k]=L,S=l*l+m*m;if(!S)continue;
    const E=2n*q*k-l*b-m*c, D=rad*S-E*E;
    if(D<0n)continue;
    const z=sqrt(D);
    if(z*z!==D){let key=L.join();axes.set(key,(axes.get(key)||0)+other.w);continue}
    for(const sign of z===0n?[0n]:[z,-z]){
     const p=normPoint(-b*S-l*E+m*sign,-c*S-m*E-l*sign,2n*q*S),key=p.join();
     if(!forbidden.has(key))candidates.set(key,(candidates.get(key)||0)+other.w);
    }
   }
   for(const w of axes.values()){max=Math.max(max,w+anchor.w);irrationalAxes++}
   for(const w of candidates.values()){max=Math.max(max,w+anchor.w);rationalCandidates++}
  }
  for(let i=0;i<lines.length;i++){
   const [,b,c,d]=lines[i].f;let group=new Map;
   for(let j=i+1;j<lines.length;j++){const [,e,f,g]=lines[j].f,det=b*f-c*e;if(!det)continue;
    const p=normPoint(c*g-d*f,d*e-b*g,det),key=p.join();if(!forbidden.has(key))group.set(key,(group.get(key)||0)+lines[j].w);
   }
   for(const w of group.values())max=Math.max(max,lines[i].w+w);
  }
  if(row.winningPole?.q)throw Error("unexpected irrational winner");
  const pole=row.winningPole?.p?.map(BigInt);
  function image(p){if(!pole)return [...p,1n];const [x,y,h]=pole,u=h*p[0]-x,v=h*p[1]-y;return [u,v,u*u+v*v]}
  const ai=A.map(image),bi=B.map(image),matrix=ai.map(a=>bi.map(b=>{
   const u=a[0]*b[2]-b[0]*a[2],v=a[1]*b[2]-b[1]*a[2],D=(a[2]*b[2])**2n,N=u*u+v*v,g=gcd(N,D);return [N/g,D/g].join("/");
  }));
  let C=0;for(let i=0;i<n;i++)for(let j=0;j<n;j++)for(let k=j+1;k<n;k++){if(matrix[i][j]===matrix[i][k])C++;if(matrix[j][i]===matrix[k][i])C++}
  const K=new Set(matrix.flat()).size;
  if(max!==row.max||C!==row.actual.C||K!==row.actual.palette||curves.length!==row.curves)throw Error("review mismatch "+row.name+" "+n+" "+JSON.stringify({max,C,K}));
  return {name:row.name,n,curves:curves.length,max,C,K,rationalCandidates,irrationalAxes,agreement:true};
 }
 return rows.map(scope);
}
console.log(JSON.stringify(review(JSON.parse(fs.readFileSync(process.argv[2],"utf8"))),null,2));
