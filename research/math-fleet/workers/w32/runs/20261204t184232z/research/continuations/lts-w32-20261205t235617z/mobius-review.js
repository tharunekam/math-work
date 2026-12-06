"use strict";
const fs=require("fs");
function review(cases){
 const abs=a=>a<0n?-a:a,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a},can=(a,b,c)=>{let g=gcd(gcd(a,b),c);if(c<0n)g=-g;return [a/g,b/g,c/g]},rat=(a,b)=>{let g=gcd(a,b);return a/g+"/"+b/g},sq=(x,y)=>x*x+y*y;
 return cases.map(row=>{
  let A=row.A.map(p=>p.map(BigInt)),B=row.B.map(p=>p.map(BigInt)),[ax,ay]=A[0],d=B.map(([x,y])=>[x-ax,y-ay,sq(x-ax,y-ay)]),m=new Map(),n=B.length,collinear=0;
  // Scale each triple of reciprocal coordinates to a common integer denominator.
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
   let L=d[i][2]*d[j][2]*d[k][2],[[x,y],[u,v],[s,t]]=[i,j,k].map(l=>[d[l][0]*(L/d[l][2]),d[l][1]*(L/d[l][2])]);
   let det=2n*(x*(v-t)+u*(t-y)+s*(y-v));if(!det){collinear++;continue}
   let X=sq(x,y)*(v-t)+sq(u,v)*(t-y)+sq(s,t)*(y-v);
   let Y=sq(x,y)*(s-u)+sq(u,v)*(x-s)+sq(s,t)*(u-x);
   if(!X&&!Y)continue;let c=can(X,Y,det*L),key=c.join(",");
   if(m.has(key))m.get(key).count++;else m.set(key,{c,count:1});
  }
  let best=row.baseline,full=0,repeated=0,least=null;
  for(let {c:[X,Y,H],count} of m.values()){
   // For even n and K<n/2, at least two distinct triples share the circumcenter.
   if(count<2)continue;repeated++;let L=X*X+Y*Y,[P,Q,R]=can(ax*L+X*H,ay*L+Y*H,L);
   let image=([x,y])=>{let u=R*x-P,v=R*y-Q,w=sq(u,v);return [u,v,w]};
   let AA=A.map(image),BB=B.map(image);if([...AA,...BB].some(p=>p[2]===0n))continue;
   let S=new Set(),lim=Math.min(row.threshold,best-1);function add(a,b){let [x,y,h]=a,[u,v,l]=b;S.add(rat(sq(x*l-u*h,y*l-v*h),(h*l)**2n))}
   for(let b of BB){add(AA[0],b);if(S.size>lim)break}if(S.size>lim)continue;full++;
   outer:for(let a of AA)for(let b of BB){add(a,b);if(S.size>lim)break outer}
   if(S.size<=lim){best=S.size;least=[P,Q,R].map(String)}
  }
  if(best!==row.best||m.size!==row.distinctCenters||collinear!==row.triples-row.noncollinear)throw Error("review mismatch "+row.name+" "+n);
  // Compare complete winning rational palette, not only its cardinality:
  const [P,Q,R]=row.pole?row.pole.map(BigInt):[0n,0n,1n];
  const image=([x,y])=>{if(!row.pole)return [x,y,1n];let u=R*x-P,v=R*y-Q;return [u,v,sq(u,v)]};
  let S=new Set();for(let [x,y,h] of A.map(image))for(let [u,v,l] of B.map(image))S.add(rat(sq(x*l-u*h,y*l-v*h),(h*l)**2n*(row.pole?1n:1n)));
  // First program stores squared norm of raw integer difference divided by both pole norms.
  // Coordinate inversion of scaled coordinates introduces a common R^2 factor.
  let expected=new Set(row.palette.map(v=>{let [a,b]=v.split("/").map(BigInt);return rat(a*(row.pole?R*R:1n),b)}));
  if(S.size!==expected.size||[...S].some(v=>!expected.has(v)))throw Error("full palette mismatch");
  return {name:row.name,n,distinctCenters:m.size,repeatedCenters:repeated,maxMultiplicity:[...m.values()].reduce((a,v)=>Math.max(a,v.count),0),full,best,least,completePaletteAgreement:true};
 })
}
console.log(JSON.stringify(review(JSON.parse(fs.readFileSync(process.argv[2],"utf8"))),null,2));
