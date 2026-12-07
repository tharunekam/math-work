import assert from "node:assert/strict";
function forbiddenCrossRatios(){
 const patterns=[],I=[1,0],v=a=>[a,1];
 for(let a=1;a<=2;a++)for(let b=1;b<=2;b++)for(let c=1;c<=2;c++)patterns.push([v(0),v(a),v(a+b),v(a+b+c)]);
 for(const d of [I,[1,2],[-1,2],[1,3],[-1,3]])patterns.push([v(-1),v(0),v(1),d]);
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),det=(x,y)=>x[0]*y[1]-x[1]*y[0];const ratios=new Set,perPattern=[];
 for(const A of patterns){const orbit=new Set;
 for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(j!==i)for(let k=0;k<4;k++)if(k!==i&&k!==j){
  const l=6-i-j-k,up=det(A[i],A[k])*det(A[j],A[l]),down=det(A[i],A[l])*det(A[j],A[k]),g=gcd(up,down)*Math.sign(down);
  const key=up/g+"/"+(down/g);ratios.add(key);orbit.add(key);
 }perPattern.push([...orbit].sort());}
 return {patterns,ratios:[...ratios].sort(),perPattern};
}function greedyMask(p){
 const meta=forbiddenCrossRatios(),mod=x=>(x%p+p)%p,inv=new Int32Array(p);inv[1]=1;
 for(let i=2;i<p;i++)inv[i]=mod(-Math.floor(p/i)*inv[p%i]);
 const C=[...new Set(meta.ratios.map(s=>{const [a,b]=s.split("/").map(Number);return mod(a)*inv[b%p]%p;}))];
 const marks=new Uint8Array(p+1),A=[];
 const toVec=x=>x===p?[1,0]:[x,1],det=(a,b)=>mod(a[0]*b[1]-a[1]*b[0]);
 const add=z=>{
  const c=toVec(z);
  for(let i=0;i<A.length;i++)for(let j=0;j<i;j++){
   const a=toVec(A[j]),b=toVec(A[i]),ac=det(a,c),bc=det(b,c);
   for(const r of C){const t=r*bc%p,n=mod(ac*b[0]-t*a[0]),d=mod(ac*b[1]-t*a[1]);marks[d?n*inv[d]%p:p]=1;}
  }
  A.push(z);marks[z]=1;
 };
 add(p);
 for(let i=0;i<p;i++)if(!marks[i])add(i);
 return {p,A,ratios:C.length};
}function group(p) {
 const mod=x=>(x%p+p)%p,inv=Array(p).fill(0);inv[1]=1;for(let k=2;k<p;k++)inv[k]=(p-Math.floor(p/k)*inv[p%k]%p)%p;
 const enc=(a,b,c,d)=>((a*p+b)*p+c)*p+d,canon=(a,b,c,d)=>Math.min(enc(mod(a),mod(b),mod(c),mod(d)),enc(mod(-a),mod(-b),mod(-c),mod(-d)));
 const I=canon(1,0,0,1),queue=[I],map=new Map([[I,0]]),N=[],values=[];
 for(let i=0;i<queue.length;i++){
  let x=queue[i];const d=x%p;x=(x-d)/p;const c=x%p;x=(x-c)/p;const b=x%p,a=(x-b)/p;values.push(d?b*inv[d]%p:p);
  const z=[canon(a,a+b,c,c+d),canon(a,b-a,c,d-c),canon(b,-a,d,-c)];N.push(z.map(y=>{if(!map.has(y)){map.set(y,queue.length);queue.push(y);}return map.get(y);}));
 }
 const cycles=[],seen=new Uint8Array(N.length);
 for(let i=0;i<N.length;i++)if(!seen[i]){const cyc=[];let x=i;do{seen[x]=1;cyc.push(x);x=N[x][0];}while(x!==i);cycles.push(cyc);}
 return {p,N,values,cycles};
}
function verifyMask(g,A,construct=true){
 const {N,values,cycles}=g,Y=values.map(v=>A.includes(v)),used=new Int32Array(N.length).fill(-1);
 if(construct){
  for(let x=0;x<N.length;x++)if(Y[x]&&Y[N[x][0]]&&Y[N[x][1]]){
    const z=N[x][2];if(Y[z]||used[z]!==-1)throw Error("invalid rotation reservation");used[z]=x;
  }
 }
 function aug(x,seen,marks){
  for(let k=0;k<marks;k++){const y=N[x][k];if(Y[y]||seen.has(y))continue;seen.add(y);
   const z=used[y];if(z===-1||(!construct||N[z][2]!==y)&&aug(z,seen,marks)){used[y]=x;return true;}}
  return false;
 }
 let matched=0,required=0;for(const cyc of cycles)for(const x of cyc)if(Y[x]){required++;
  if(construct&&used[N[x][2]]===x)matched++;else if(aug(x,new Set,construct?2:3))matched++;
 }
 return [matched,required];
}
const data=forbiddenCrossRatios();assert.equal(data.ratios.length,33);
for(const p of [7,11,13,17,19,23,29,31,37,41,43,47,53,59,101,1009,10007,100003,1000003]){
 const {A,ratios}=greedyMask(p);
 if(p<=59){const [x,y]=verifyMask(group(p),A,true);assert.equal(x,y);}
 console.log(JSON.stringify({p,k:A.length,ratios}));
}
const X=[],right=new Set,left=new Set;
for(let a=-1;a<=1;a++)for(let b=-1;b<=1;b++)for(let c=-1;c<=1;c++)for(let d=-1;d<=1;d++)if(a*d-b*c===1)X.push([a,b,c,d]);
for(const [a,b,c,d]of X){
 for(const z of [[a,b,c,d],[a,a+b,c,c+d],[a,b-a,c,d-c],[b,-a,d,-c],[-b,a,-d,c]])right.add(z+"");
 for(const z of [[a,b,c,d],[a+c,b+d,c,d],[a-c,b-d,c,d],[-c,-d,a,b],[c,d,-a,-b]])left.add(z+"");
}
assert.deepEqual([X.length,right.size,new Set([...right,...left]).size],[20,36,44]);
