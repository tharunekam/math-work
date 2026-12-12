// Node.js, no dependencies. Exact six-repair restricted-model witnesses.
const assert = require("node:assert/strict");
const A=[7,25,42,52], B=[7,19,41,42,28,52];
const union=[...new Set([...A,...B])];
for(const s of union) for(const t of union) assert.notEqual(s|t,63);
const deg=(arr,i)=>arr.filter(s=>s&(1<<i)).length;
for(let i=0;i<6;i++){assert.equal(deg(A,i),2);assert.equal(deg(B,i),3);}
function gcd(a,b){return b===0n?a:gcd(b,a%b)}
function choose(n,k){let a=1n;for(let i=1;i<=k;i++)a=a*BigInt(n-i+1)/BigInt(i);return a}
function fact(n){let a=1n;for(let i=2;i<=n;i++)a*=BigInt(i);return a}
let witnesses=0,pairChecks=0,examples=[];
for(let r=3;r<=80;r++){
  const a=(r%2===0)?r/2:(r-3)/2,b=r%2;
  const masks=[...Array.from({length:a},()=>A).flat(),...Array.from({length:b},()=>B).flat()];
  assert.equal(masks.length,2*r);
  for(let i=0;i<6;i++)assert.equal(deg(masks,i),r);
  const repairs=Array.from({length:6},(_,i)=>masks.flatMap((s,j)=>s&(1<<i)?[j]:[]));
  assert.equal(new Set(repairs.map(x=>x.join(","))).size,6);
  for(let q=2*r;q<Math.ceil(9*r/4);q++){
    if(q<r+3)continue;
    const labels=[...masks,...Array(q-2*r).fill(0)];
    for(let i=0;i<q;i++)for(let j=i+1;j<q;j++){assert.notEqual(labels[i]|labels[j],63);pairChecks++;}
    witnesses++;
    if(r<=8&&q===2*r){const n=fact(r)*(choose(q,r)-6n),d=BigInt(q)**BigInt(r),g=gcd(n,d);examples.push({k:q-2,r,q,bound:[String(n/g),String(d/g)]});}
  }
}
console.log(JSON.stringify({unionSupports:union,compatibilityChecks:union.length**2,witnesses,pairChecks,examples},null,2));
