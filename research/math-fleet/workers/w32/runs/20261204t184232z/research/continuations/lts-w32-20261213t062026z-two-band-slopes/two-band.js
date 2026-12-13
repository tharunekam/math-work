"use strict";
const experiment = function experiment(){
 const assert=(v,m)=>{if(!v)throw Error(m)};
 const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]];
 const norm=a=>a[0]*a[0]+a[1]*a[1];
 const g=[[2n,1n],[3n,2n],[10n,1n],[10n,3n],[28n,15n],[22n,23n]].reduce(mul,[1n,0n]);
 const gc=[g[0],-g[1]];
 const conv=(a,b)=>{const r=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]+=a[i]*b[j];return r};
 const shifted=(a,c)=>a.map((v,i)=>i===0?v+c:v);
 const pool=(d,control)=>Array.from({length:2**d},(_,bits)=>{let p=[1n];for(let j=0;j<d;j++){const b=BigInt(j+2);p=conv(p,bits>>j&1?[b,control?-1n:1n]:[1n,b]);}return p;});
 function run(d,t,control,mode){
  const M=2*d+1,D=M+d,hs=pool(d,control),A=[],B=[];
  const append=(arr,p,s)=>{let c=Array(D+1).fill(0n);for(let j=0;j<p.length;j++){c[j]=p[j];c[M+j]=BigInt(s)*p[j];}arr.push({c,s});};
  if(mode==="fan"){
   const C=1n+hs.reduce((m,p)=>p.reduce((s,x)=>s+(x<0n?-x:x),0n)>m?p.reduce((s,x)=>s+(x<0n?-x:x),0n):m,0n);
   for(let j=1;j<=t;j++){let c=BigInt(j)*4n*C;append(A,[c],1);append(B,[c],2);for(let p of hs){append(A,shifted(p,c),2);append(B,shifted(p,c),1);}}
  }else{for(let i=0;i<hs.length;i++){append(A,hs[i],mode==="common"?1:1+(i%2));append(B,hs[i].map(v=>-v),mode==="common"?1:1+(i%2));}}
  const powers=(z)=>{let p=[[1n,0n]];for(let i=1;i<=D;i++)p.push(mul(p[i-1],z));return p;};
  const gp=powers(g),cp=powers(gc),basis=gp.map((x,j)=>mul(x,cp[D-j]));
  const point=c=>c.reduce((p,x,j)=>add(p,[x*basis[j][0],x*basis[j][1]]),[0n,0n]);
  const AA=A.map(a=>point(a.c)),BB=B.map(b=>point(b.c));
  const n=A.length;assert(B.length===n,"balance");assert(new Set([...AA,...BB].map(p=>p.join(","))).size===2*n,"disjoint");
  const spec=new Map(),reverse=new Map(),pinsA=Array.from({length:n},()=>new Map()),pinsB=Array.from({length:n},()=>new Map()),crossA=Array.from({length:n},()=>new Map()),crossB=Array.from({length:n},()=>new Map());
  const inc=(map,key)=>map.set(key,(map.get(key)||0)+1);
  let unequal=0;
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
   const v=A[i].c.map((x,k)=>x-B[j].c[k]);
   const ac=Array.from({length:D+1},(_,k)=>v.slice(k).reduce((s,x,l)=>s+x*v[l],0n)).join(",");
   const L=norm([AA[i][0]-BB[j][0],AA[i][1]-BB[j][1]]).toString();
   assert(L!=="0","zero");
   assert(!spec.has(ac)||spec.get(ac)===L,"autocorr equality");
   assert(!reverse.has(L)||reverse.get(L)===ac,"actual extra collision");
   spec.set(ac,L);reverse.set(L,ac);inc(pinsA[i],L);inc(pinsB[j],L);
   if(A[i].s!==B[j].s){unequal++;inc(crossA[i],L);inc(crossB[j],L);}
  }
  const max=(map)=>Math.max(0,...map.values());
  const mx=maps=>Math.max(...maps.map(max));
  const counts=maps=>maps.map(max);
  const bound=Math.max(mx(crossA),mx(crossB));assert(bound<=4,"slope bound");
  if(mode==="common"&&!control)assert(spec.size===(3**d+1)/2,"relative ratio count");
  if(mode==="fan"&&!control)assert(mx(pinsA)>=2**d&&mx(pinsB)>=2**d,"fan certificate");
  return {d,t,control,mode,n,edges:n*n,palette:spec.size,unequal_edges:unequal,max_unequal_fiber:bound,max_pinned_A:mx(pinsA),max_pinned_B:mx(pinsB),pins_with_fiber_at_least_h_A:counts(pinsA).filter(x=>x>=2**d).length,pins_with_fiber_at_least_h_B:counts(pinsB).filter(x=>x>=2**d).length};
 }
 const rows=[];
 for(let d=1;d<=6;d++){
  for(let mode of ["common","mixed"])rows.push(run(d,1,false,mode));
  for(let t of [1,2])for(let control of [false,true])rows.push(run(d,t,control,"fan"));
 }
 return {classification:"RESEARCH_ONLY",gaussian_angle:[g[0].toString(),g[1].toString()],split_norms:[5,13,101,109,1009,1013],all_distances_exact_integer_coordinates:true,all_autocorrelation_labels_exactly_decoded:true,total_edges:rows.reduce((s,r)=>s+r.edges,0),rows};
};
console.log(JSON.stringify(experiment(),null,2));
