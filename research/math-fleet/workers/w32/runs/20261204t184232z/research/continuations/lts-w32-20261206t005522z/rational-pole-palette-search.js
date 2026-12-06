"use strict";
const fs=require("fs");
function actualSearch(rows){
 const abs=x=>x<0n?-x:x,gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return abs(a)},canon=xs=>{let d=xs.reduce(gcd,0n);if(!d)return xs;if(xs.find(x=>x)<0n)d=-d;return xs.map(x=>x/d)},normPoint=(x,y,h)=>{let g=gcd(gcd(x,y),h);if(h<0n)g=-g;return [x/g,y/g,h/g]},sq=p=>p[0]**2n+p[1]**2n,dist=(p,q)=>sq([p[0]-q[0],p[1]-q[1]]);
 const sqrt=n=>{if(n===0n)return 0n;let k=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){let t=(k+n/k)>>1n;if(t>=k)return k;k=t}};
 function scope(row){
  const A=row.A.map(p=>p.map(BigInt)),B=row.B.map(p=>p.map(BigInt)),n=A.length,all=[...A,...B],dict=new Map,forbidden=new Set(all.map(p=>[...p,1n].join()));
  for(const [X,Y] of [[A,B],[B,A]])for(const a of X)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let b=Y[i],c=Y[j],r=dist(a,b),s=dist(a,c),f=canon([r-s,2n*(s*b[0]-r*c[0]),2n*(s*b[1]-r*c[1]),r*sq(c)-s*sq(b)]);dict.set(f.join(),f)}
  const curves=[...dict.values()], candidates=new Map;
  function put(p){if(!forbidden.has(p.join()))candidates.set(p.join(),p)}
  for(let i=0;i<curves.length;i++)for(let j=i+1;j<curves.length;j++){
   let f=curves[i],g=curves[j];if(!f[0]&&!g[0]){const [,b,c,d]=f,[,e,h,k]=g,det=b*h-c*e;if(det)put(normPoint(c*k-d*h,d*e-b*k,det));continue}
   if(!f[0])[f,g]=[g,f];
   const [q,b,c,d]=f,[r,e,h,k]=g,L=canon([q*e-r*b,q*h-r*c,q*k-r*d]),[l,m,v]=L,S=l*l+m*m;if(!S)continue;
   const E=2n*q*v-l*b-m*c,D=(b*b+c*c-4n*q*d)*S-E*E;if(D<0n)continue;
   const z=sqrt(D);if(z*z!==D)continue;
   put(normPoint(-b*S-l*E+m*z,-c*S-m*E-l*z,2n*q*S));if(z)put(normPoint(-b*S-l*E-m*z,-c*S-m*E+l*z,2n*q*S));
  }
  const baseline=new Set(A.flatMap(a=>B.map(b=>dist(a,b).toString()))),D=A.map(a=>B.map(b=>dist(a,b)));
  let best=baseline.size,pole=null,bestPalette=[...baseline].map(x=>x+"/1"),count=0;
  for(const p of candidates.values()){
   const [x,y,h]=p,f=all.map(a=>(h*a[0]-x)**2n+(h*a[1]-y)**2n),palette=new Set;
   for(let i=0;i<n;i++)for(let j=0;j<n;j++){const v=f[i]*f[n+j],u=D[i][j],g=gcd(u,v);palette.add([u/g,v/g].join("/"))}
   count++;if(palette.size<best){best=palette.size;pole=p.map(String);bestPalette=[...palette]}
  }
  return {name:row.name,n,baseline:baseline.size,candidates:count,best,pole,palette:bestPalette};
 }
 return rows.map(scope);
}
console.log(JSON.stringify(actualSearch(JSON.parse(fs.readFileSync(process.argv[2],"utf8"))),null,2));
