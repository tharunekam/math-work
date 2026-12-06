"use strict";
function assert(p){if(!p) throw Error("failed exact certificate");}
const v=[1000,1637,1156,1799,1000,2159,1270,1091,1000,1468,1524,1000,1000,1091,1000,1000];
const slacks=v.map((x,mask)=>{
  let sum=0;
  for(const [offset,weight] of [[0,2],[1,1],[3,1],[4,2]]) {
    const bit=1<<offset, used=mask|bit;
    if(!(mask&bit) && (used&1)) sum+=weight*v[used>>1];
  }
  return 17*x-6*sum;
});
assert(slacks.every(x=>x>=0) && Math.max(...v)<3*Math.min(...v));
const p=[1n,0n], first=[0n,0n,4n,8n,9n,8n,8n];
for(let m=2;m<=6;++m){
  let t=0n;for(let j=2;j<=m;++j)t+=first[j]*p[m-j];
  p.push(t); assert(4n*t*7n**BigInt(m)>=20n**BigInt(m));
}
let excess=-(20n**5n);
for(let k=2;k<=5;++k)excess+=first[k]*7n**BigInt(k)*20n**BigInt(5-k);
assert(excess===32236n);
assert(49n*20n**4n<140n*24n*7n**4n);
assert(120n**4000n>12n*140n*4000n**3n*119n**4000n);
assert(4001n**3n*119n<4000n**3n*120n);
// e>8/3, e<3, and e^4>48 imply the simple logarithmic cutoffs.
assert(12000n*4000n**2n*3n**27n<8n**27n);
assert(48n*3n**4n<8n**4n);
assert(9*9*49*20<12000*7);
assert(8000*(4000-27*120)>4*120*4000);
console.log(JSON.stringify({ordinaryTransferSlacks:slacks,swappedSmallValues:p.map(String),
  lowerGrowthExcess:String(excess),singleLongBase:4000,multiLongRange:"2 <= L <= n/4000"},null,2));
