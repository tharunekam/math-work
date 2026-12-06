'use strict';
function audit(){
 const assert=(v,msg)=>{if(!v)throw Error(msg)};
 const edges=[];for(let i=1;i<8;i++)for(let j=i+1;j<8;j++)edges.push([i,j]);
 const e=(x,y)=>x===0||y===0?0:1<<edges.findIndex(([a,b])=>a===Math.min(x,y)&&b===Math.max(x,y));
 const planes=[],lines=[];
 for(let u=1;u<8;u++)for(let v=u+1;v<8;v++){const L=[u,v,u^v].sort((a,b)=>a-b);if(u!==L[0]||v!==L[1])continue;const li=lines.length;lines.push(L);for(let x=0;x<8;x++){const P=[x,x^u,x^v,x^u^v].sort((a,b)=>a-b);if(x!==P[0])continue;const masks=[];for(let i=0;i<4;i++){const [a,b,c]=P.filter((_,j)=>i!==j);masks.push(e(a,b)^e(a,c)^e(b,c))}assert(masks.reduce((a,b)=>a^b,0)===0,"face dependency");planes.push({li,P,masks})}}
 assert(edges.length===21&&lines.length===7&&planes.length===14,"geometry");
 const parity=x=>{x^=x>>>16;x^=x>>>8;x^=x>>>4;return (0x6996>>>(x&15))&1};
 const counts=Array(128).fill(0);let feasible=0;
 for(let g=0;g<1<<21;g++){let zero=0,one=0;for(const p of planes){const a=parity(g&p.masks[0]);if(parity(g&p.masks[1])===a&&parity(g&p.masks[2])===a&&parity(g&p.masks[3])===a){const b=1<<p.li;if(a===0)zero|=b;else one|=b}}if(zero&one)continue;feasible++;const free=127^(zero|one);for(let x=free;;x=(x-1)&free){counts[zero|x]++;if(!x)break}}
 const image=new Set();for(let f=0;f<128;f++){let t=0;for(let j=0;j<7;j++){const [a,b,c]=lines[j];t|=(((f>>(a-1))^(f>>(b-1))^(f>>(c-1)))&1)<<j}image.add(t)}
 assert(image.size===16,"Cayley image");
 for(let t=0;t<128;t++)assert(counts[t]===(image.has(t)?325311:321618),"classification");
 // Independent inclusion-exclusion: for each subset of forbidden planes,
 // solve its affine linear equations directly, without enumerating graphs.
 const histograms={};let subsets=0;
 for(const t of [0,1]){
  let count=0,hist=Array(22).fill(0),consistent=0;
  for(let s=0;s<1<<14;s++){
   subsets++;const basis=Array(21).fill(0);let rank=0,ok=true;
   for(let i=0;i<14&&ok;i++)if(s&(1<<i)){const p=planes[i],rhs=(t>>p.li)&1;
    for(const mask of p.masks.slice(0,3)){let row=mask|(rhs<<21);
     for(let j=20;j>=0;j--)if(row&(1<<j)){if(basis[j])row^=basis[j];else{basis[j]=row;rank++;row=0;break}}
     if(row===1<<21){ok=false;break}
    }
   }
   if(ok){consistent++;const sign=parity(s)?-1:1;hist[rank]+=sign;count+=sign*2**(21-rank)}
  }
  assert(count===counts[t],"independent rank inclusion-exclusion");
  histograms[t]={consistent,hist,count};
 }
 // Exact normalized coverage: each 2-space lies in 2^(m-2)-1 3-spaces.
 for(let m=3;m<=16;m++){const N=2n**BigInt(m),num=(N-1n)*(N-2n)*(N-4n),den=168n;
  assert(num%den===0n,"Gaussian integer");
  const W=num/den,lambda=N/4n-1n;
  assert(W*21n===((N-1n)*(N-2n)/2n)*lambda,"edge cover");
 }
 return {normalizedGraphs:2**21,templateCases:128,planeTests:14*2**21,feasibleForSomeTemplate:feasible,cayleyImage:image.size,compatibleCount:counts[0],incompatibleCount:counts[1],inclusionExclusionSubsets:subsets,histograms,coverageChecks:14};
}
console.log(JSON.stringify(audit()));
