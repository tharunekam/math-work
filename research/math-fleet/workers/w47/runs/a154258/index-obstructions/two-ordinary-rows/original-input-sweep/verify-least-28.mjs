import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
const packets=JSON.parse(readFileSync(new URL('./least-28-certificates.json',import.meta.url)));
const pow=(a,e,m)=>{let r=1n;while(e){if(e&1n)r=r*a%m;a=a*a%m;e>>=1n}return r};
const gcd=(x,y)=>{while(y){const z=x%y;x=y;y=z}return x};
for(const v of packets){
 const F=[0n,1n];while(F.length<=Math.max(v.first_impossible_square_index,v.s,v.t))F.push(F.at(-1)+F.at(-2));const n=BigInt(v.n),p=BigInt(v.p),u=v.first_impossible_square_index;
 assert.ok(F[u]**2n>=n);assert.equal(n,p+F[v.s]+F[v.t]**2n);assert.ok(p%2n===1n&&((F[v.s]|F[v.t])&1n));
 const distinct=new Set();function prime(q){if(distinct.has(q))return;if(q<1000n){assert.ok(q>=2n);for(let i=2n;i*i<=q;i++)assert.notEqual(q%i,0n);return}const c=v.prime_certificates[String(q)],a=BigInt(c.a);assert.ok(c);let prod=1n;for(const [r,e]of c.factors){const b=BigInt(r);prime(b);assert.ok(e>0);prod*=b**BigInt(e);assert.equal(gcd(pow(a,(q-1n)/b,q)-1n,q),1n)}assert.equal(prod,q-1n);assert.equal(pow(a,q-1n,q),1n);distinct.add(q)}prime(p);
 const d=new Map(v.earlier.map(([s,t,q])=>[[s,t].join(),BigInt(q)]));let pairs=0;for(let s=2;s<v.s;s++)for(let t=2;t<u;t++){const r=n-F[s]-F[t]**2n;if(r<=2n||!(r&1n)||!((F[s]|F[t])&1n))continue;const q=d.get([s,t].join());assert.ok(q>1n&&q<r&&r%q===0n);pairs++}assert.equal(pairs,v.earlier.length);console.log(JSON.stringify({n:v.n,least_ordinary:v.s,prime:v.p,excluded_earlier_pairs:pairs,pratt_nodes:distinct.size}));}
