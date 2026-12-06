"use strict";
const fs=require("fs");
function experiment(inputs){
 const abs=x=>x<0n?-x:x, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){let t=a%b;a=b;b=t}return a},g3=(x,y,z)=>gcd(gcd(x,y),z), norm=([x,y])=>x*x+y*y,sub=([x,y],[u,v])=>[x-u,y-v],dot=([x,y],[u,v])=>x*u+y*v,det=([x,y],[u,v])=>x*v-y*u;
 const frac=(x,y)=>{let g=gcd(x,y);return `${x/g}/${y/g}`},canon=(x,y,h)=>{let g=g3(x,y,h)*(h<0n?-1n:1n);return [x/g,y/g,h/g]},str=p=>p.map(String);
 function palette(A,B,pole,limit=Infinity){let dA=pole?A.map(([x,y])=>norm([pole[2]*x-pole[0],pole[2]*y-pole[1]])):A.map(()=>1n),dB=pole?B.map(([x,y])=>norm([pole[2]*x-pole[0],pole[2]*y-pole[1]])):B.map(()=>1n);if(dA.includes(0n)||dB.includes(0n))return null;let D=new Set();for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){D.add(frac(norm(sub(A[i],B[j])),dA[i]*dB[j]));if(D.size>limit)return D;}return D}
 function solve(A,B,name){
  let n=B.length,baseline=palette(A,B,null).size,threshold=Math.min(Math.floor((n-1)/2),baseline-1),best=baseline,pole=null;
  let a=A[0],d=B.map(b=>sub(b,a)),r=d.map(norm),seen=new Set(),triples=0,noncollinear=0,pinned=0,valid=0,full=0, improvements=[];
  // Two equations in the circumcenter of the reciprocal points.
  function eq(i,j){return [2n*(d[i][0]*r[j]-d[j][0]*r[i]),2n*(d[i][1]*r[j]-d[j][1]*r[i]),r[j]-r[i]]}
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let [u,v,s]=eq(i,j);for(let k=j+1;k<n;k++){triples++;let [w,z,t]=eq(i,k),h=u*z-v*w;if(!h)continue;noncollinear++;
   let [x,y,H]=canon(s*z-v*t,u*t-s*w,h);if(!x&&!y)continue;let key=`${x},${y},${H}`;if(seen.has(key))continue;seen.add(key);
   let S=new Set(),lim=Math.min(threshold,best-1);for(let l=0;l<n;l++){S.add(frac(H-2n*(x*d[l][0]+y*d[l][1]),r[l]));if(S.size>lim)break}if(S.size>lim)continue;pinned++;
   let L=x*x+y*y,P=canon(a[0]*L+x*H,a[1]*L+y*H,L);if([...A,...B].some(b=>P[2]*b[0]===P[0]&&P[2]*b[1]===P[1]))continue;valid++;
   let pal=palette(A,B,P,lim);full++;if(pal&&pal.size<=lim){best=pal.size;pole=P;improvements.push({pole:str(P),count:best})}
  }}
  let winner=palette(A,B,pole);if(winner.size!==best)throw Error("winner mismatch");
  // Independent coordinate construction using the rational image coordinates, then subtraction.
  const image=p=>{if(!pole)return [p[0],p[1],1n];let x=p[0]*pole[2]-pole[0],y=p[1]*pole[2]-pole[1];return [x,y,x*x+y*y]};let AA=A.map(image),BB=B.map(image),check=new Set();
  for(let [x,y,h] of AA)for(let [u,v,l] of BB)check.add(frac((x*l-u*h)**2n+(y*l-v*h)**2n,(h*l)**2n));if(check.size!==winner.size)throw Error("independent coordinate recount mismatch");
  return {name,n,baseline,threshold,best,pole:pole?str(pole):null,triples,noncollinear,distinctCenters:seen.size,pinned,valid,full,improvements,A:A.map(str),B:B.map(str),palette:[...winner].sort(),independentCount:check.size};
 }
 let pts=[];for(let x=-16;x<=16;x++)for(let y=-16;y<=16;y++)pts.push([BigInt(x),BigInt(y)]);pts.sort((a,b)=>Number(norm(a)-norm(b))||Number(a[0]-b[0])||Number(a[1]-b[1]));
 let out=[];for(let n of [16,32,64]){let A=pts.filter(p=>(p[0]+p[1])%2n===0n).slice(0,n),B=pts.filter(p=>(p[0]+p[1])%2n!==0n).slice(0,n);out.push(solve(A,B,"compact"));if(n===32){let p=[17n,9n],P=[...A,...B].map(z=>sub(z,p)),R=P.map(norm),L=R.reduce((a,b)=>a/gcd(a,b)*b,1n),Q=P.map(([x,y],i)=>[x*(L/R[i]),y*(L/R[i])]);out.push(solve(Q.slice(0,n),Q.slice(n),"inverted-compact-control"))}}
 for(let i=0;i<inputs.length;i++)for(let n of [16,32,64]){let P=inputs[i].nearest512.slice(0,2*n).map(z=>z.xy.map(BigInt));out.push(solve(P.filter((_,j)=>j%2===0),P.filter((_,j)=>j%2!==0),"sparse-block-"+(i+1)))}
 return out;
}
console.log(JSON.stringify(experiment(process.argv.slice(2).map(p=>JSON.parse(fs.readFileSync(p,"utf8")))),null,2));
