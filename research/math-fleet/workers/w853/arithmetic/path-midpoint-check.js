"use strict";
const {distanceMinor} = require("./distance-minor.js");

// [product x] det(I-XD_exterior)^(-2), via unordered pointed set partitions.
function markedExterior(sites) {
  const k=sites.length, size=1<<k, weights=Array(size).fill(0n), card=new Uint8Array(size);
  for(let m=1;m<size;++m) {
    card[m]=1+card[m&(m-1)];if(card[m]<2)continue;
    const a=sites.filter((_,i)=>(m>>i)&1);let q=BigInt(a.at(-1)-a[0])*(1n<<BigInt(a.length-2));
    for(let j=1;j<a.length;++j)q*=BigInt(a[j]-a[j-1]);weights[m]=q;
  }
  const p=Array.from({length:(k>>1)+1},()=>Array(size).fill(0n));p[0][0]=1n;
  for(let m=1;m<size;++m)for(let t=m;t;t=(t-1)&m)if((t&(m&-m))&&weights[t])
    for(let b=1;2*b<=card[m];++b)p[b][m]+=weights[t]*p[b-1][m^t];
  let value=0n,factorial=1n;
  for(let b=0;2*b<=k;++b){factorial*=BigInt(b+1);value+=factorial*p[b][size-1];}
  return value;
}
function verify(limit=14) {
  const rows=[];
  for(let n=3;n<=limit;++n) {
    let count=0,zeros=0,largest=0n;
    for(let i=0;i+2<n;++i) {
      const left=distanceMinor(n,[i],[i+1])+distanceMinor(n,[i+1],[i+2])-2n*distanceMinor(n,[i],[i+2]);
      const outside=Array.from({length:n},(_,i)=>i).filter(j=>j<i||j>i+2);
      const right=2n*markedExterior(outside);
      if(left!==right||left<0n)throw Error("failed midpoint identity: "+[n,i]);
      if(!left)++zeros;if(left>largest)largest=left;++count;
    }
    rows.push({n,verifiedTriples:count,zeroTriples:zeros,largestDifference:String(largest)});
  }
  return rows;
}
module.exports={markedExterior,verify};
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
