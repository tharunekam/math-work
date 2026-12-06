"use strict";
const fs=require("fs");
function twoSidedAudit(witnesses){
const parity=[[0,0,0],[0,1,1],[1,0,1],[1,1,0]];
const words=k=>{let w=[[]];for(let i=0;i<k;i++)w=w.flatMap(x=>parity.map(y=>x.concat(y)));return w};
const masks=k=>{let w=[[]];for(let i=0;i<k;i++)w=w.flatMap(x=>[-1,0,1,2].map(y=>x.concat(y)));return w};
function cap(M,A,h){
 let o=0,u=0,v=0;
 for(let j=0;j<A.length;j++){
   let bits=M.slice(3*j,3*j+3).split("").map(Number),m=bits.reduce((a,b)=>a+b,0);
   if(m===3||(A[j]>=0&&bits[A[j]]))return 0;
   if(A[j]<0){if(m===1)o++}
   else if(m===0)u++;
   else if(m===1)v++;
 }
 if(o>h)return 0;
 let poly=[1];
 for(let factor of [...Array(u).fill(2),...Array(v).fill(1)]){let p=Array(poly.length+1).fill(0);for(let i=0;i<poly.length;i++){p[i]+=poly[i];p[i+1]+=factor*poly[i]}poly=p}
 return 2**o*poly.slice(0,h-o+1).reduce((a,b)=>a+b,0)
}
let tagDecisions=0,patternTests=0,maxSingle=[];
for(let k of [1,2,3]){
 const ts=words(k),es=masks(k),allObs=Array.from({length:2**(3*k)},(_,i)=>i.toString(2).padStart(3*k,"0"));
 let max=0;
 for(let A of es)for(let h=0;h<=k;h++){
  let obs=new Map();
  for(let t=0;t<ts.length;t++)for(let E of es){
   if(E.filter(x=>x>=0).length>h)continue;
   const M=ts[t].map((x,i)=>x&&A[Math.floor(i/3)]!==i%3&&E[Math.floor(i/3)]!==i%3?1:0).join("");
   if(!obs.has(M))obs.set(M,new Set());obs.get(M).add(t);tagDecisions++;
  }
  for(let M of allObs){
   let c=cap(M,A,h);if(c!==(obs.get(M)?.size||0))throw Error("coefficient count");
   if(h===1&&A.filter(x=>x>=0).length<=1)max=Math.max(max,c);patternTests++;
  }
 }
 if(max!==3)throw Error("single global maximum");
 maxSingle.push({k,max})
}
let totalPairs=0,patternHistograms=0,pinFibers=0,rows=[];
for(let W of Object.values(witnesses)){
 const {row,primes}=W,k=row.k,e=row.e,P=BigInt(W.P),ts=words(k);
 const powers=primes.map(p=>BigInt(p)**BigInt(e));
 const roots=powers.map(q=>{for(let r=1n;r<q;r++)if((r*r+1n)%q===0n)return r;throw Error("no split root")});
 const read=x=>({t:x.t,b:BigInt(x.b),x:BigInt(x.xy[0]),y:BigInt(x.xy[1])}),A=W.A.map(read),B=W.B.map(read);
 let hist=new Map(),supports=new Map(),maxFiber=0,maxTags=0,allPrimePairs=0;
 const erase=a=>Array.from({length:k},(_,j)=>{let hits=powers.slice(3*j,3*j+3).map((p,i)=>a.b%p===0n?i:-1).filter(i=>i>=0);if(hits.length>1)throw Error("erasure budget");return hits[0]??-1});
 for(let a of A){
  if(a.x*a.x+a.y*a.y!==P*a.b*a.b)throw Error("bad radial norm");
  const E=erase(a),pins=new Map();
  for(let b of B){
   if(b.x*b.x+b.y*b.y!==P*b.b*b.b)throw Error("bad B norm");
   let X=a.x-b.x,Y=a.y-b.y,N=X*X+Y*Y;
   let M=powers.map((q,i)=>{
    let left=(X+roots[i]*Y)%q,right=(X-roots[i]*Y)%q;
    let bit=left*right%q!==0n?1:0;
    if(bit!==(N%q!==0n?1:0))throw Error("split residue discrepancy");return bit
   }).join("");
   const F=erase(b),expected=ts[a.t].map((x,i)=>x!==ts[b.t][i]&&E[Math.floor(i/3)]!==i%3&&F[Math.floor(i/3)]!==i%3?1:0).join("");
   if(M!==expected)throw Error("two-sided signature");
   for(let j=0;j<k;j++)if(!M.slice(3*j,3*j+3).includes("0"))throw Error("coverage");
   if(!M.includes("1"))allPrimePairs++;
   supports.set(M,(supports.get(M)||0)+1);hist.set(N,(hist.get(N)||0)+1);
   if(!pins.has(N))pins.set(N,{count:0,tags:new Set(),M});let f=pins.get(N);f.count++;f.tags.add(b.t);totalPairs++;
  }
  for(let [N,f] of pins){let c=cap(f.M,E,1);if(f.tags.size>c||f.count>(N>=P*a.b*a.b?1:2)*c||c>3)throw Error("physical fiber cap");maxFiber=Math.max(maxFiber,f.count);maxTags=Math.max(maxTags,f.tags.size);pinFibers++}
 }
 let expectedHist=new Map(W.hist.map(([N,c])=>[BigInt(N),c]));
 if(hist.size!==expectedHist.size||[...hist].some(([N,c])=>expectedHist.get(N)!==c))throw Error("witness histogram mismatch");
 let g=0n;for(let N of hist.keys()){let x=N;while(x)[g,x]=[x,g%x]}if(g!==1n)throw Error("not primitive");
 patternHistograms+=supports.size;
 rows.push({n:row.n,K:hist.size,supportPatterns:supports.size,allPrimePairs,maxFiber,maxTags,gcd:String(g)})
}
return {tagDecisions,patternTests,maxSingle,totalPairs,pinFibers,patternHistograms,rows}
}
console.log(JSON.stringify(twoSidedAudit(JSON.parse(fs.readFileSync(process.argv[2],"utf8"))),null,2));
