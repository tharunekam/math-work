import { readFileSync } from "node:fs";
import assert from "node:assert/strict";

function finiteCertificate(rowIndices, parity, ceiling, budget) {
  const fib = [0n, 1n];
  while (fib.length <= Math.max(ceiling, ...rowIndices)) fib.push(fib.at(-2)+fib.at(-1));
  const shifts = [...new Set(rowIndices.flatMap(s => fib.slice(2, ceiling+1)
    .filter(y => Number((fib[s]+y)%2n)!==parity && ((fib[s]|y)&1n)).map(y => fib[s]+y*y)))]
    .sort((a,b)=>a<b?-1:a>b?1:0);
  const bits = shifts.map((_,i)=>1n<<BigInt(i));
  const full = (1n << BigInt(bits.length)) - 1n;
  function count(x) {let n=0;while(x){n++;x&=x-1n}return n}
  function gcd(a,b) {if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a}
  function power(a,e,m) {let r=1n;while(e){if(e&1n)r=r*a%m;a=a*a%m;e>>=1n}return r}
  const cachePrime = new Map();
  function certifiedPrime(p) {
    if (cachePrime.has(p)) return cachePrime.get(p);
    if (p>=(1n<<64n)) return false;
    let d=p-1n,h=0;
    while(!(d&1n)){h++;d>>=1n}
    const answer=[2n,325n,9375n,28178n,450775n,9780504n,1795265022n].every(w=>{
      if(w%p===0n)return true;
      let z=power(w,d,p);
      if(z===1n||z===p-1n)return true;
      for(let i=1;i<h;i++){z=z*z%p;if(z===p-1n)return true}
      return false;
    });
    cachePrime.set(p,answer);
    return answer;
  }
  const labels=new Map();
  function primeGroup(p) {
    if(labels.has(p))return labels.get(p);
    const buckets=new Map();
    for(let i=0;i<shifts.length;i++){
      const r=shifts[i]%p;
      buckets.set(r,(buckets.get(r)??0n)|bits[i]);
    }
    const many=[...buckets.values()].filter(m=>count(m)>1);
    const o={p,tag:1n<<BigInt(labels.size),buckets,many,largest:many.reduce((a,m)=>Math.max(a,count(m)),1)};
    labels.set(p,o);
    return o;
  }
  const small=[];
  for(let q=3;q<=401;q+=2)if(!small.some(o=>q%Number(o.p)===0))small.push(primeGroup(BigInt(q)));
  const pair=shifts.map(()=>[]), wild=new Set();
  for(let i=1;i<shifts.length;i++)for(let j=0;j<i;j++){
    let d=shifts[i]-shifts[j], choices=[];
    while(!(d&1n))d>>=1n;
    for(const o of small)if(d%o.p===0n){
      choices.push([o.tag,o.buckets.get(shifts[i]%o.p)]);
      while(d%o.p===0n)d/=o.p;
    }
    if(d>1n){
      let block=[[d,0n]];
      for(let h=0;h<shifts.length;h++){
        const next=[];
        for(const [u,mask]of block){
          const g=gcd(shifts[h]-shifts[i],u);
          if(g===1n)next.push([u,mask]);
          else if(g===u)next.push([u,mask|bits[h]]);
          else {
            let rest=u, common=g;
            while(common>1n){rest/=common;common=gcd(rest,g)}
            if(rest>1n)next.push([rest,mask]);
            next.push([u/rest,mask|bits[h]]);
          }
        }
        block=next;
      }
      for(const [u,m] of block){
        if(certifiedPrime(u))choices.push([primeGroup(u).tag,m]);
        else {wild.add(m);choices.push([0n,m])}
      }
    }
    pair[i][j]=choices;
  }
  const byCap=[...labels.values()].filter(o=>o.largest>1).sort((a,b)=>b.largest-a.largest);
  const wilds=[...wild].map(m=>[m,count(m)]).sort((a,b)=>b[1]-a[1]);
  const dead=new Set();let nodes=0,caps=0,forced=0;
  function visit(mask,used,left) {
    nodes++;
    const n=count(mask);
    if(n<=left)return true;
    if(!left)return false;
    const memo=mask+":"+used+":"+left;
    if(dead.has(memo))return false;
    let wildCap=1;
    for(const [m,size]of wilds){if(size<=wildCap)break;wildCap=Math.max(wildCap,count(m&mask))}
    const best=[];
    for(const o of byCap){
      if(o.largest<=wildCap||(best.length>left&&o.largest<=best[left][0]))break;
      if(used&o.tag)continue;
      let cap=1;
      for(const m of o.many)cap=Math.max(cap,count(mask&m));
      if(cap<=wildCap)continue;
      let j=0;
      while(j<best.length&&best[j][0]>=cap)j++;
      best.splice(j,0,[cap,o]);
      if(best.length>left+1)best.pop();
    }
    const cap=best.map(x=>x[0]);
    while(cap.length<=left)cap.push(wildCap);
    const total=cap.slice(0,left).reduce((a,b)=>a+b,0);
    if(total<n){caps++;dead.add(memo);return false}
    if(best.length&&total-cap[0]+cap[left]<n){
      forced++;
      const o=best[0][1];
      for(const m of o.buckets.values())if((mask&m)&&visit(mask&~m,used|o.tag,left-1))return true;
      dead.add(memo);return false;
    }
    const idx=[];
    for(let i=0;i<bits.length&&idx.length<=left;i++)if(mask&bits[i])idx.push(i);
    const choices=new Map();
    for(let i=1;i<idx.length;i++)for(let j=0;j<i;j++)for(const [tag,m]of pair[idx[i]][idx[j]]){
      if(used&tag)continue;
      const rest=mask&~m;
      choices.set(tag+":"+rest,[tag,rest,count(rest)]);
    }
    for(const [tag,rest]of [...choices.values()].sort((a,b)=>a[2]-b[2]))
      if(visit(rest,used|tag,left-1))return true;
    dead.add(memo);
    return false;
  }
  return {covered:visit(full,0n,budget),nodes,cap_prunes:caps,forced_steps:forced,shifts:shifts.length};
}

const result = finiteCertificate([2,4,5],1,55,9);
if(result.covered || result.shifts!==108)throw Error("A covering branch survived.");
console.log(JSON.stringify(result));

const row = JSON.parse(readFileSync(new URL("nine-prime-three-row.json", import.meta.url), "utf8"));
const a = BigInt(row.progression), M = BigInt(row.modulus);
const columns = row.predecessor_cover.map(pair => pair.map(BigInt));
assert.equal(columns.length, 9);
assert.equal(new Set(columns.map(([p])=>p)).size, 9);
for (const [p,r] of columns) {
  assert(p>=3n && (p&1n) && a%p===r && r>=0n && r<p);
  const n=Number(p);
  assert(Number.isSafeInteger(n));
  for (let d=2;d*d<=n;d++) assert(n%d!==0);
}
assert.equal(M,columns.reduce((v,[p])=>v*p,2n));
assert(0n<=a && a<M && (a&1n));
const fib=[0n,1n];
while(fib.length<=55)fib.push(fib.at(-2)+fib.at(-1));
const gcd=(a,b)=>b?gcd(b,a%b):a;
const coprime=new Set();
for(const s of [2,4,5])for(let t=2;t<=55;t++){
  const shift=fib[s]+fib[t]**2n;
  if((shift&1n)||!((fib[s]|fib[t])&1n))continue;
  if(t<55) assert(columns.some(([p,r])=>shift%p===r));
  if(gcd((a-shift%M+M)%M,M)===1n)coprime.add(String(shift));
}
assert.deepEqual([...coprime].sort(),row.new_coprime_shifts.slice().sort());
console.log("All nine prime labels, the predecessor cover and the new unit shift passed.");

const witness=row.concrete_prime;
const prime=BigInt(witness.prime), input=BigInt(witness.input), shift=BigInt(witness.shift);
function modPow(a,exponent,n){
  let value=1n;
  while(exponent){if(exponent&1n)value=value*a%n;a=a*a%n;exponent>>=1n}
  return value;
}
let known=1n;
for(const {q,e,a:base} of witness.pocklington){
  assert(q>=2 && e>=1);
  for(let d=2;d*d<=q;d++)assert(q%d!==0);
  const label=BigInt(q), w=BigInt(base);
  known*=label**BigInt(e);
  assert.equal(modPow(w,prime-1n,prime),1n);
  assert.equal(gcd((modPow(w,(prime-1n)/label,prime)-1n+prime)%prime,prime),1n);
}
assert.equal(known,BigInt(witness.known_factor));
assert.equal(known*BigInt(witness.cofactor),prime-1n);
assert(known*known>prime);
assert.equal(input%M,a);
assert.equal(input,prime+shift);
assert.equal(shift,fib[witness.s]+fib[witness.t]**2n);
for(const s of [2,4,5])for(let t=2;t<55;t++){
  const u=fib[s]+fib[t]**2n;
  if((u&1n)||!((fib[s]|fib[t])&1n))continue;
  const residual=input-u;
  assert(columns.some(([q])=>residual>q&&residual%q===0n));
}
console.log("Pocklington and explicit first square index for input "+input+" passed.");
