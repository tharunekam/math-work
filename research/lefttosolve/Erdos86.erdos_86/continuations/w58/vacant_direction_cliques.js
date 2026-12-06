"use strict";

function check(cond,label){if(!cond)throw Error(label);}
function cube(n){
  const N=1<<n, ids=Array.from({length:N},()=>[]);let ec=0;
  for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!((x>>i)&1)){ids[x][i]=ids[x^(1<<i)][i]=ec++;}
  return function(mask){
    const bit=(x,i)=>(mask>>>ids[x][i])&1, b=Array(n).fill(0),v=Array.from({length:n},()=>Array(n).fill(0)),o=Array.from({length:n},()=>Array(n).fill(0));
    let full=0;
    for(let i=0;i<n;i++){
      v[i][i]=N/4;
      for(let x=0;x<N;x++)b[i]+=2*bit(x,i)-1;
      for(let j=0;j<i;j++)for(let x=0;x<N;x++)if(!(x&((1<<i)|(1<<j)))){
        const a=bit(x,i),aa=bit(x^(1<<j),i),bb=bit(x,j),c=bit(x^(1<<i),j),sum=a+aa+bb+c;
        full+=+(sum===4);
        if(sum===0){v[i][j]++;v[j][i]++;}
        if(sum===2&&a===aa){o[i][j]++;o[j][i]++;}
      }
    }
    return {n,N,b,v,o,full};
  };
}
let weightChecks=0,markedSubsets=0,centeredBadPairs=0,cliques=0,recurrences=0,thresholdCliques=0;
function tests(data) {
  const {n,N,b,v,o,full}=data;
  if(full)return false;
  const H=Array.from({length:n},(_,i)=>i).filter(i=>2*b[i]>=N);
  for(const i of H)for(const j of H)if(i<j && 32*(v[i][j]-o[i][j])<=N){
    // At gamma=1/2, theta=1/8, the negative cosine cutoff is 1/6.
    const cov=4*N*(v[i][j]-o[i][j])-b[i]*b[j];
    check(cov<0 && 36*cov**2>=(N*N-b[i]**2)*(N*N-b[j]**2),"centered conflict cap");centeredBadPairs++;
  }
  for(let k=1;k<5**n;k++){
    let a=k;const w=b.map(()=>{const r=a%5-2;a=Math.floor(a/5);return r;});
    let sum=0;
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)sum+=w[i]*w[j]*(v[i][j]-o[i][j]);
    const dot=w.reduce((a,z,i)=>a+z*b[i],0);
    check(4*N*sum>=dot*dot,"whole signed Gram");weightChecks++;
  }
  for(let mask=1;mask<1<<H.length;mask++){
    const cut=H.filter((_,k)=>(mask>>k)&1),s=cut.length;
    let sum=0, high=false;
    for(const i of cut)for(const j of cut){sum+=Math.max(0,v[i][j]-o[i][j]);if(i!==j&&32*(v[i][j]-o[i][j])>N)high=true;}
    check(16*sum>=N*s*s,"marked second moment");
    check(high||s<=7,"one-eighth threshold independence");markedSubsets++;
  }
  for(let mask=1;mask<3**H.length;mask++){
    let z=mask;const w=H.map(()=>{const a=z%3;z=Math.floor(z/3);return a;});
    const mass=w.reduce((a,b)=>a+b,0);if(!mass)continue;
    for(const threshold of [false,true]){
      // Entries scaled by 8; threshold rescaling has denominator 7.
      const W=H.map(i=>H.map(j=>Math.max(0,32*(v[i][j]-o[i][j])/N-(threshold?1:0))));
      const Z=[1,mass];
      for(let r=2;r<=4;r++){
        let count=0;
        function extend(xs,prod){
          if(xs.length===r){count+=prod;return;}
          for(let i=0;i<H.length;i++){
            let p=prod*w[i];
            for(const j of xs)p*=W[i][j];
            if(p)extend(xs.concat(i),p);
          }
        }
        extend([],1);Z.push(count);const edges=r*(r-1)/2, floor=threshold?1:2;
        check(count>=mass**r*floor**edges,"marked clique density");
        // Both sides are exact integers and these small graphs allow safe products.
        check(BigInt(count)*BigInt(Z[r-2])>=BigInt(floor)*BigInt(Z[r-1])**2n,"relative clique recursion");
        recurrences++;if(threshold)thresholdCliques++;else cliques++;
      }
    }
  }
  return true;
}
const q3=cube(3),q4=cube(4);let q3pass=0,q4pass=0;
for(let mask=0;mask<4096;mask++)q3pass+=+tests(q3(mask));
let seed=20261206;
for(let k=0;k<16384;k++){seed=(Math.imul(1664525,seed)+1013904223)>>>0;q4pass+=+tests(q4(seed));}
const A=q4(0xe7dbe77e);
check(A.full===0&&A.b.every(x=>x===A.N/2)&&A.v.every((row,i)=>row.every((z,j)=>i===j||!z)),"Q4 sharp bound");
tests(A);
console.log(JSON.stringify({q3pass,q4Samples:16384,q4pass,weightChecks,markedSubsets,centeredBadPairs,cliques,thresholdCliques,recurrences,
  sharp:{dimension:4,mask:"e7dbe77e",rowBiasNumerators:A.b,denominator:A.N,independentDirections:4}},null,2));
