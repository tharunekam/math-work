import {pathToFileURL} from 'node:url';
import {solve, checkAll} from './complete-three-fibers.mjs';
const Z=BigInt;
function factor(n){let f=[];for(let p=2;p*p<=n;p+=(p===2?1:2)){if(n%p)continue;let e=0;while(n%p===0){n/=p;e++}f.push([p,e])}if(n>1)f.push([n,1]);return f}
function compactSupports(abc,extraModuli=[]){let dif=[[0,1],[0,2],[1,2]],factors=dif.map(([i,j])=>factor(Math.abs(abc[j]-abc[i])).map(q=>q[0])),primes=[...new Set(factors.flat())].sort((a,b)=>a-b);if(primes.length>23)throw Error('dimension');let masks=abc.map((a,i)=>{let ps=new Set(dif.flatMap(([j,k],p)=>i===j||i===k?factors[p]:[])),out=[0];primes.forEach((p,j)=>{if(ps.has(p)&&a%p!==0)out=out.concat(out.map(s=>s+(1<<j)))});return out});let w=new Set(masks[2]),ds=new Map([[0,1n]]);function d(mask){if(!ds.has(mask)){let low=mask&-mask;ds.set(mask,d(mask^low)*Z(primes[31-Math.clz32(low)]))}return ds.get(mask)}function pow(a,b,p){let r=1n;for(;b;b>>=1n,a=a*a%p)if(b&1n)r=r*a%p;return r}
let leg=masks.map((M,i)=>{let qs=factor(abc[i]).map(y=>Z(y[0])).filter(p=>p>2n);return M.filter(m=>qs.every(p=>pow(d(m)%p,(p-1n)/2n,p)===1n))});w=new Set(leg[2]);let arr=[];for(let u of leg[0])for(let v of leg[1])if(w.has(u^v))arr.push([u,v,u^v]);let initial=arr.length;
for(let M of [64,81,25,49,11,13,17,19,23,29,31,37,41,43,47,53,59,61,125,169,289,529,2809,...extraModuli]){const sq=Array.from(new Set(Array.from({length:M},(_,i)=>i*i%M))),W=Math.ceil(M/32),maps=abc.map(()=>new Map),lookup=abc.map(()=>new Map);function table(i,mask){if(maps[i].has(mask))return maps[i].get(mask);let f=Number(d(mask)%Z(M)),V;if(lookup[i].has(f))V=lookup[i].get(f);else{let v=new Uint8Array(M);for(let x of sq)v[f*x%M]=1;V=new Uint32Array(W);let a=abc[i]%M;for(let x=0;x<M;x++)if(v[(1+a*x)%M])V[x>>5]|=1<<(x%32);lookup[i].set(f,V)}maps[i].set(mask,V);return V}arr=arr.filter(([a,b,c])=>{let A=table(0,a),B=table(1,b),C=table(2,c);for(let j=0;j<W;j++)if(A[j]&B[j]&C[j])return true;return false})}
return {primes,initial,rows:arr.map(v=>v.map(m=>String(d(m))))}}

function field(x,y){
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
  x=Z(x);y=Z(y);return x*y/gcd(x,y)**2n;
}
function period(d,limit=30000){
  if(d===1n)return 0;
  let s=Z(Math.floor(Math.sqrt(Number(d))));
  while((s+1n)**2n<=d)s++;
  while(s*s>d)s--;
  let p=0n,q=1n,a=s;
  for(let i=1;i<=limit;i++){p=q*a-p;q=(d-p*p)/q;a=(s+p)/q;if(q===1n)return i}
  return Infinity;
}
function verify(abc){
  const kernel=abc.map(n=>factor(n).reduce((a,[p,e])=>e%2?a*Z(p):a,1n));
  const classes=compactSupports(abc).rows;
  const periods=new Map, answers=new Set;
  let pairs=0;
  for(const ds of classes){
    const fields=[[0,1],[0,2],[1,2]].map(([i,j])=>field(field(kernel[i],kernel[j]),ds[3-i-j]));
    const indices=fields.map(d=>{if(!periods.has(d))periods.set(d,period(d));return periods.get(d)});
    const common=fields.includes(1n)?0:[2,1,0][indices.indexOf(Math.max(...indices))];
    const order=[common,...[0,1,2].filter(i=>i!==common)];
    const A=order.map(i=>abc[i]),D=order.map(i=>ds[i]);
    const row=solve(A,D,true);const check=checkAll(A,[row],[D]);
    pairs+=check.pairs;for(const x of row.sol)answers.add(x);
  }
  return {abc,classes:classes.length,orbit_pairs:pairs,marks:[...answers].sort((u,v)=>Z(u)<Z(v)?-1:1)};
}
export {verify, compactSupports, period, field};
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
for(const t of [7,33,44,45,808]){const b=12*t+7;console.log(JSON.stringify(verify([1,b,(t+1)*b+1])))}
for(const a of [2,22,28,160])console.log(JSON.stringify(verify([a,3*a+1,24*a*a+12*a+1])));
}
