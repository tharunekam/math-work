import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const {rows,T,first:z,prime_nodes:nodes}=JSON.parse(readFileSync(new URL('./odd-twelve-index-181.json',import.meta.url)));
const pow=(a,e,n)=>{let r=1n;while(e){if(e&1n)r=r*a%n;a=a*a%n;e>>=1n}return r};
const gcd=(x,y)=>{while(y){const z=x%y;x=y;y=z}return x};
const seen=new Set();function prove(q){if(seen.has(q))return;assert.ok(q>=2n);if(q<1000n){for(let i=2n;i*i<=q;i++)assert.notEqual(q%i,0n)}else{const c=nodes[String(q)];assert.ok(c);const a=BigInt(c.a);assert.equal(pow(a,q-1n,q),1n);let prod=1n;for(const [v,e]of c.factors){const d=BigInt(v);prove(d);assert.ok(e>0);prod*=d**BigInt(e);assert.equal(gcd(pow(a,(q-1n)/d,q)-1n,q),1n)}assert.equal(prod,q-1n)}seen.add(q)}
const a=BigInt(z.residue),n=BigInt(z.n),p=BigInt(z.prime),M=BigInt(z.modulus);prove(p);assert.equal(n%M,a);const qs=z.lower_cover.map(([q,r])=>[BigInt(q),BigInt(r)]);assert.equal(new Set(qs.map(v=>v[0])).size,12);let product=2n;for(const [q,r]of qs){for(let d=2n;d*d<=q;d++)assert.notEqual(q%d,0n);assert.equal(a%q,r);product*=q}assert.equal(product,M);
const F=[0n,1n];while(F.length<=T)F.push(F.at(-1)+F.at(-2));const prev=new Set();for(const s of rows)for(let t=2;t<T;t++)if(F[t]&1n){const h=F[s]+F[t]**2n;prev.add(h);assert.ok(qs.some(([q,r])=>h%q===r&&(n-h)%q===0n&&n-h>q))}assert.equal(prev.size,z.distinct_shifts_before);assert.equal(n,p+F[z.s]+F[T]**2n);assert.equal(p%2n,1n);assert.equal(gcd(M,p),1n);console.log(JSON.stringify({n:z.n,prime:z.prime,first_squared_index:T,distinct_earlier:prev.size,crt_modulus:z.modulus}));
