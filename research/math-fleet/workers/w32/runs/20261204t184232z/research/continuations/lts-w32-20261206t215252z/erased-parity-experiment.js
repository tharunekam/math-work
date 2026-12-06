"use strict";
function erasedExperiment(){
const blocks=[[5,13,17],[29,37,41],[101,109,113]], parity=[[0,0,0],[0,1,1],[1,0,1],[1,1,0]];
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],norm=([a,b])=>a*a+b*b;
const pow=(z,e)=>{let w=[1n,0n];while(e--)w=mul(w,z);return w};
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
const primePoint=p=>{for(let a=1;a*a<p;a++){let b=Math.sqrt(p-a*a);if(Number.isInteger(b))return [BigInt(a),BigInt(b)]}throw Error("not split")};
const words=k=>{let w=[[]];for(let i=0;i<k;i++)w=w.flatMap(x=>parity.map(y=>x.concat(y)));return w};
const masks=k=>{let w=[[]];for(let i=0;i<k;i++)w=w.flatMap(x=>[-1,0,1,2].map(y=>x.concat(y)));return w};
let summaries=[],witnesses={},pairs=0,signatureChecks=0,exactFiberChecks=0,allNormChecks=0,tagChecks=0,localPatternChecks=0;
for(let k of [1,2,3]){
 let ts=words(k),es=masks(k);
 for(let s of ts){let obs=new Map();for(let t=0;t<ts.length;t++)for(let E of es){let M=s.map((b,i)=>b!==ts[t][i]&&E[Math.floor(i/3)]!==i%3?1:0).join("");if(!obs.has(M))obs.set(M,new Set());obs.get(M).add(t);tagChecks++}
 for(let [M,t] of obs){let odd=0;for(let j=0;j<k;j++)if(M.slice(3*j,3*j+3).split("1").length===2)odd++;if(t.size!==2**odd)throw Error("local completion count");localPatternChecks++}}
}
for(let k of [2,3])for(let e of [1,2]){
 const primes=blocks.slice(0,k).flat(),powers=primes.map(p=>BigInt(p)**BigInt(e)),P=powers.reduce((x,y)=>x*y,1n),ts=words(k),zs=ts.map(t=>t.reduce((z,b,i)=>{let [x,y]=primePoint(primes[i]);return mul(z,pow([x,b?-y:y],e))},[1n,0n]));
 const blockProducts=()=>{let cs=[1n];for(let j=0;j<k;j++)cs=cs.flatMap(c=>powers.slice(j*3,j*3+3).map(p=>c*p));return cs};
 const make=(mode,n,side,scale)=>{
   const pool=[];
   for(let i=0;i<ts.length;i++){
     let t=(i*(k===2?5:17))%ts.length,coeffs=[];
     if(mode==="one-global")coeffs=powers.slice();
     else if(mode==="one-block-each")coeffs=blockProducts();
     else if(mode==="tag-coupled"){
       for(let shift=0;shift<3;shift++){let c=1n;for(let j=0;j<k;j++){let code=parity.findIndex(z=>z.every((v,l)=>v===ts[t][3*j+l]));c*=powers[3*j+(code+shift)%3]}coeffs.push(c)}
       coeffs=Array.from(new Set(coeffs));
     }else if(mode==="unit-global")coeffs=side===1?[1n,...powers]:powers.slice();
     else if(mode==="unit-block")coeffs=side===1?[1n,...blockProducts()]:blockProducts();
     coeffs.sort((a,b)=>a<b?-1:a>b?1:0);
     for(let j=0;j<coeffs.length;j++){let b=coeffs[j]*BigInt(scale);pool.push({t,i,j,b,xy:zs[t].map(x=>BigInt(side)*x*b)})}
   }
   pool.sort((a,b)=>a.j-b.j||a.i-b.i);return pool.slice(0,n);
 };
 for(let mode of ["one-global","one-block-each","tag-coupled","unit-global","unit-block"])for(let scale of [1,2])for(let n of [16,32,64,128]){
   let A=make(mode,n,1,1),B=make(mode,n,-1,scale);if(A.length!==n||B.length!==n)continue;
   if(new Set([...A,...B].map(a=>a.xy.join(","))).size!==2*n)throw Error("intersection");
   let hist=new Map(),audit=new Map(),G=0n,minN=null,maxN=0n;
   for(let a of A)for(let b of B){
     let N=norm([a.xy[0]-b.xy[0],a.xy[1]-b.xy[1]]);if(!N)throw Error("zero");
     for(let j=0;j<k;j++)if(!powers.slice(j*3,j*3+3).some(p=>N%p===0n))throw Error("cover");
     hist.set(N,(hist.get(N)||0)+1);G=gcd(G,N);if(minN===null||N<minN)minN=N;if(N>maxN)maxN=N;pairs++;
   }
   for(let b of B)for(let a of A){
     let N=P*(a.b*a.b+b.b*b.b)-2n*(a.xy[0]*b.xy[0]+a.xy[1]*b.xy[1]);audit.set(N,(audit.get(N)||0)+1);allNormChecks++;
   }
   if(audit.size!==hist.size||[...hist].some(([N,c])=>audit.get(N)!==c))throw Error("hist mismatch");
   let maxPin=0,maxTagFiber=0,maxObservedOdd=0,unitPins=0;
   for(let a of A.filter(x=>x.b===1n)){
     unitPins++;let pin=new Map();
     for(let b of B){
       let N=norm([a.xy[0]-b.xy[0],a.xy[1]-b.xy[1]]);
       let missing=powers.map((p,i)=>N%p!==0n),erased=powers.map(p=>b.b%p===0n);
       if(missing.some((v,i)=>v!==(ts[a.t][i]!==ts[b.t][i]&&!erased[i])))throw Error("signature");
       let odd=0;for(let j=0;j<k;j++){let m=missing.slice(3*j,3*j+3).filter(Boolean).length;if(m===1)odd++;if(erased.slice(3*j,3*j+3).filter(Boolean).length>1)throw Error("too many erasures")}
       let f=pin.get(N)||{tags:new Set(),m:0,odd};f.tags.add(b.t);f.m++;pin.set(N,f);signatureChecks++;
     }
     for(let [N,f] of pin){if(f.tags.size>2**f.odd||f.m>(N>=P?1:2)*2**f.odd)throw Error("erasure bound");maxPin=Math.max(maxPin,f.m);maxTagFiber=Math.max(maxTagFiber,f.tags.size);maxObservedOdd=Math.max(maxObservedOdd,f.odd);exactFiberChecks++}
   }
   let maxb=[...A,...B].reduce((m,x)=>x.b>m?x.b:m,0n);
   let row={k,e,mode,scale,n,K:hist.size,gcd:String(G),maxMultiplicity:Math.max(...hist.values()),maxPin,maxTagFiber,maxObservedOdd,unitPins,belowPeriod:maxb*maxb<P,maxRadialRatio:Number(maxb)/Math.sqrt(Number(P)),minN:String(minN),maxN:String(maxN)};
   summaries.push(row);
   if(G===1n&&(!witnesses[n]||row.K<witnesses[n].row.K)){
     const save=a=>({t:a.t,b:String(a.b),xy:a.xy.map(String)});
     witnesses[n]={row,primes,P:String(P),A:A.map(save),B:B.map(save),hist:[...hist].sort((a,b)=>a[0]<b[0]?-1:1).map(([N,c])=>[String(N),c])}
   }
 }
}
return {summaries,witnesses,pairs,signatureChecks,exactFiberChecks,allNormChecks,tagChecks,localPatternChecks}
}
const r=erasedExperiment(); console.log(JSON.stringify(r,null,2));
