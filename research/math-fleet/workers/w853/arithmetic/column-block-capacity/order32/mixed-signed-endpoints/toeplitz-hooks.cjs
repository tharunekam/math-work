"use strict";
// Every edge with endpoints i<j has baseline weight 1*j + (-i)*1.
// A correction d at lag z may instead reserve exactly its future endpoint.
function permanent(profile,holeRows=0n,holeCols=0n){
 const n=profile.length;
 if(!n||n>32||profile[0]!==0||profile.some(x=>!Number.isSafeInteger(x)))throw Error("profile");
 const change=[];for(let d=1;d<n;d++)if(profile[d]!==d)change.push([d,profile[d]-d]);
 const bits=BigInt(n),mask=(1n<<bits)-1n,m=n+1;
 const pack=(a,b,c,d,rr,cc)=>((BigInt(((a*m+b)*m+c)*m+d)<<bits|rr)<<bits)|cc;
 let front=new Map([[pack(0,0,0,0,holeRows,holeCols),1n]]),peak=1;
 for(let k=0;k<n;k++){
  const next=new Map(),allowed=change.filter(x=>k+x[0]<n).map(([d,step])=>[1n<<BigInt(d),step]);
  for(const [key,val] of front){if(!val)continue;const cc=key&mask,rr=(key>>bits)&mask;
   let t=Number(key>>(2n*bits));const d=t%m;t=(t-d)/m;const c=t%m;t=(t-c)/m;const b=t%m;const a=(t-b)/m;
   // Each row action changes either free rows or an already open column.
   const rows=[],cols=[];
   if(rr&1n)rows.push([0,0,0,0,0n,1]);else{
    rows.push([1,0,0,0,0n,1]);if(k)rows.push([0,1,0,0,0n,-k]);
    if(c&&k)rows.push([0,0,-1,0,0n,c*k]);if(d)rows.push([0,0,0,-1,0n,d]);
    for(const [bit,x] of allowed)if(!(cc&bit))rows.push([0,0,0,0,bit,x]);}
   if(cc&1n)cols.push([0,0,0,0,0n,1]);else{
    cols.push([0,0,1,0,0n,1]);if(k)cols.push([0,0,0,1,0n,-k]);
    if(a&&k)cols.push([-1,0,0,0,0n,a*k]);if(b)cols.push([0,-1,0,0,0n,b]);
    for(const [bit,x] of allowed)if(!(rr&bit))cols.push([0,0,0,0,bit,x]);}
   for(const r of rows)for(const z of cols){const A=a+r[0]+z[0],B=b+r[1]+z[1],C=c+r[2]+z[2],D=d+r[3]+z[3];
     if(A+B>n-1-k||C+D>n-1-k)continue;
     const newKey=pack(A,B,C,D,(rr|z[4])>>1n,(cc|r[4])>>1n),v=val*BigInt(r[5]*z[5]);next.set(newKey,(next.get(newKey)||0n)+v);}
  }
  front=next;peak=Math.max(peak,front.size);
 }return{value:front.get(0n)||0n,peak};
}

function split(profile,base){
 const n=profile.length,links=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>[j,profile[Math.abs(i-j)]-base[Math.abs(i-j)]]).filter(x=>x[1])),non=links.map((l,i)=>l.length?i:null).filter(x=>x!==null),tables=new Map(),bits=BigInt(n),mask=(1n<<bits)-1n;
 function reflect(a){let h=0n;for(let i=0;i<n;i++)if(a>>BigInt(i)&1n)h|=1n<<BigInt(n-1-i);return h;}
 function canon(r,c){const s=reflect(r),t=reflect(c);const A=[r<<bits|c,c<<bits|r,s<<bits|t,t<<bits|s];return A.reduce((x,y)=>x<y?x:y);}
 function rec(k,r,c,weight){if(k===non.length){const id=canon(r,c);tables.set(id,(tables.get(id)||0n)+weight);return;}
  const i=non[k];rec(k+1,r,c,weight);for(const [j,x] of links[i]){const bit=1n<<BigInt(j);if(!(c&bit))rec(k+1,r|1n<<BigInt(i),c|bit,weight*BigInt(x));}}
 rec(0,0n,0n,1n);let v=0n,cases=0,peak=0;for(const [key,x] of tables)if(x){const h=permanent(base,key>>bits,key&mask);v+=x*h.value;peak=Math.max(peak,h.peak);cases++;}
 return {value:v,classes:cases,peak};
}
module.exports={permanent,split};