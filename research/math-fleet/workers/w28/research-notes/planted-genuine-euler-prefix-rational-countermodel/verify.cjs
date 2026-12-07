"use strict";
const assert=require("node:assert/strict");
function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return a;}
function reduce(n,d){const g=gcd(n,d);return [n/g,d/g];}
function masks(ps){
  let rows=[{n:1n,d:1n,w:1n}];
  for(const num of ps){const p=BigInt(num),old=rows;rows=[];
    for(const v of old){
      rows.push({n:v.n,d:v.d,w:v.w*(p-1n)});
      rows.push({n:v.n*(p-1n),d:v.d*p,w:v.w});
    }
  }return rows;
}
const low=masks([5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]);
low.sort((a,b)=>a.n*b.d<b.n*a.d?-1:a.n*b.d>b.n*a.d?1:0);
const tail=masks([73,79,83]), tags=[67n,71n], cut=[1000n,10000n];
let largestError=[0n,1n],realizations=0;
const rows=[];
for(const [A,B] of [[3n,4n],[5n,8n]]){
  for(let j=0;j<2;j++){
    const hist=Array(tail.length).fill(0n);let excessive=0;
    for(let i=1n;i<=12n;i++)for(let k=0;k<tail.length;k++){
      const b=tail[k],tag=tags[j],tn=A*cut[j]+(20n+i)*B,td=B*cut[j];
      const extraN=b.n*(tag-1n),extraD=b.d*tag;
      let l=0,h=low.length;
      while(l<h){const mid=(l+h)>>1,z=low[mid];
        if(z.n*extraN*td<tn*z.d*extraD)l=mid+1;else h=mid;}
      assert(l<low.length);
      const n=low[l].n*extraN,d=low[l].d*extraD,err=n*td-tn*d,den=d*td;
      assert(err>=0n&&B*n-A*d>=1n);
      if(j===0) assert((B*n-A*d)*60n>B*d);
      else assert((B*n-A*d)*200n<B*d);
      if(err*largestError[1]>largestError[0]*den)largestError=reduce(err,den);
      if(err*5000n>den)excessive++;
      // The selected outer tag distinguishes the prescribed scale. The high tuple weight is ordinary.
      hist[k]+=b.w;realizations++;
    }
    for(let k=0;k<hist.length;k++)assert(hist[k]===12n*tail[k].w);
    rows.push({center:A+"/"+B,cutoff:String(cut[j]),tag:String(tags[j]),errorsAboveOneIn5000:excessive});
  }
}
assert(largestError[0]*5000n<largestError[1]);
console.log(JSON.stringify({finiteLowMasks:low.length,exactCompensations:realizations,
  largestExcess:largestError.map(String).join("/"),rows},null,2));
