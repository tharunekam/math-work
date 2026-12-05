"use strict";
const fs=require("node:fs");

function greatestCommon(a,b){while(b){const r=a%b;a=b;b=r}return a}
function lcm(a,b){return a/greatestCommon(a,b)*b}
function fibWord(p,lim){const out=[];let a=0n,b=1n;for(let i=0;i<lim;i++){out.push(a);[a,b]=[b,(a+b)%p];if(a===0n&&b===1n)return out}throw Error("nonperiodic input")}
function baseMask(base){
  const L=base.period, mark=new Uint8Array(L*L);
  for(let i=0;i<L;i+=3)for(let j=0;j<L;j+=3)mark[i*L+j]=1;
  for(let u=0;u<base.primes.length;u++){
    const p=BigInt(base.primes[u]),r=BigInt(base.residues[u]),w=fibWord(p,L),T=w.length;
    if(L%T)throw Error("base period");
    const targets=new Map();
    for(let j=0;j<T;j++){const h=w[j]*w[j]%p;let list=targets.get(h);if(!list){list=[];targets.set(h,list)}list.push(j)}
    for(let i0=0;i0<T;i0++){const js=targets.get((r+p-w[i0])%p);if(!js)continue;
      for(let i=i0;i<L;i+=T)for(const j0 of js)for(let j=j0;j<L;j+=T)mark[i*L+j]=1;}
  }
  return mark;
}
function inverse(a,p){let r0=p,r1=((a%p)+p)%p,s0=0n,s1=1n;
 while(r1){const q=r0/r1;[r0,r1]=[r1,r0-q*r1];[s0,s1]=[s1,s0-q*s1]}if(r0!==1n)throw Error("noncoprime");
 return (s0%p+p)%p;
}

function masterTable(base,Us){
 const L=base.period,gs=Us.map(U=>greatestCommon(U,L)),G=gs.reduce(lcm,1);
 if(G>720)throw Error("selected base projection requires a larger table");
 const mask=baseMask(base),rows=new Uint32Array(G*G);
 for(let i=0;i<L;i++)for(let j=0;j<L;j++)if(!mask[i*L+j])rows[(i%G)*G+j%G]++;
 const idx=[],weights=[];for(let k=0;k<rows.length;k++)if(rows[k]){idx.push(k);weights.push(BigInt(rows[k]))}
 if(weights.reduce((a,b)=>a+b,0n)!==BigInt(base.C))throw Error("invalid baseline");
 return {L,G,idx,weights};
}
function projected(master,g){const {G,idx,weights}=master;const a=Array(g*g).fill(0n);
 for(let j=0;j<idx.length;j++){const v=idx[j];a[(Math.floor(v/G)%g)*g+(v%G)%g]+=weights[j]}
 return a;
}
function applyBlock(master,U,candidates){
 const {L,G,idx,weights}=master,g=greatestCommon(L,U);
 const proj=projected(master,g),hist=Array(U*U),active=new Uint8Array(U*U).fill(1);
 for(let i=0;i<U;i++)for(let j=0;j<U;j++)hist[i*U+j]=proj[(i%g)*g+j%g];
 let remaining=hist.reduce((a,b)=>a+b,0n);const selected=[];
 for(const [ps,t] of candidates){
  const p=BigInt(ps),w=fibWord(p,t);if(w.length!==t)throw Error("wrong Fibonacci period");
  const sq=w.map(x=>x*x%p),at=new Uint32Array(t*t),refs=new Map(),counts=[];
  for(let i=0;i<t;i++)for(let j=0;j<t;j++){const v=(w[i]+sq[j])%p;let ix=refs.get(v);
   if(ix===undefined){ix=counts.length;refs.set(v,ix);counts.push(0n)}at[i*t+j]=ix}
  for(let i=0;i<U;i++)for(let j=0;j<U;j++){const h=i*U+j;if(active[h])counts[at[(i%t)*t+j%t]]+=hist[h]}
  let best=-1n,res=0n,id=-1;for(const [v,j] of refs){if(counts[j]>best||counts[j]===best&&v<res){best=counts[j];res=v;id=j}}
  if(best*p<=remaining)continue;
  selected.push({prime:ps,period:t,residue:String(res),removed:String(best)});remaining-=best;
  for(let i=0;i<U;i++)for(let j=0;j<U;j++)if(at[(i%t)*t+j%t]===id)active[i*U+j]=0;
 }
 const survivors=new Uint32Array(g*g);
 for(let i=0;i<U;i++)for(let j=0;j<U;j++)if(active[i*U+j])survivors[(i%g)*g+j%g]++;
 let total=0n;
 for(let i=0;i<idx.length;i++){const v=idx[i],key=(Math.floor(v/G)%g)*g+(v%G)%g;
  weights[i]*=BigInt(survivors[key]);total+=weights[i]}
 if(total!==remaining)throw Error("conditional CRT check");
 return {selected,C:total,g};
}
function allBlocks(base,Us,table){
 const d=masterTable(base,Us),result=[];let M=BigInt(base.modulus),r=BigInt(base.residue),T=BigInt(base.period);
 let phi=base.primes.reduce((v,p)=>v*(BigInt(p)-1n),1n);const taken=[];
 for(const U of Us){
   for(const v of taken)if(base.period%greatestCommon(U,v))throw Error("modular independence");
   const c=table.filter(([p,t])=>U%t===0&&T%BigInt(t)!==0n);
   if(!c.length)continue;
   const b=applyBlock(d,U,c);
   for(const u of b.selected){const p=BigInt(u.prime),v=BigInt(u.residue);const y=((v-r)*inverse(M,p)%p+p)%p;r+=M*y;M*=p;phi*=p-1n}
   T=T/greatestCommon(T,BigInt(U))*BigInt(U);taken.push(U);
   const den=2n*T*T*phi,num=b.C*M,h=greatestCommon(num,den),A=num/h,B=den/h;
   result.push({U,g:b.g,period:String(T),count:String(b.C),modulus:String(M),residue:String(r),weightNumerator:String(A),weightDenominator:String(B),selected:b.selected});
 }
 return {basePeriod:base.period,parity:base.parity,masterProjection:d.G,blocks:result};
}
const [baseFile,tableFile,outputFile]=process.argv.slice(2);
const base=JSON.parse(fs.readFileSync(baseFile,"utf8")).initial;
const table=JSON.parse(fs.readFileSync(tableFile,"utf8")).periods;
const orders=[432,456,440,312,408,384,450,460,348,372,444,328,344,376,424,472,366,268,426,292,474,332,356,388,404,412,428,436,452,254,262,274,278,298,302,314,326,334,346,358,362,382,386,394,398,422,446,454,458,466,478];
const b=allBlocks(base,orders,table),last=b.blocks.at(-1);
const cert={version:1,basePeriod:b.basePeriod,parity:b.parity,projection:b.masterProjection,generator:"multi-period-search.js",blocks:b.blocks.map(v=>({U:v.U,g:v.g,T:v.period,C:v.count,primes:v.selected.map(x=>[x.prime,x.period,x.residue])})),final:{period:last.period,count:last.count,modulus:last.modulus,residue:last.residue,weight_numerator:last.weightNumerator,weight_denominator:last.weightDenominator}};
fs.writeFileSync(outputFile,JSON.stringify(cert,null,2)+"\n");
