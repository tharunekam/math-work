import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { outside, conditional } from "./stripe_720_whole_plane.mjs";
import { file, rosterDigest, fresh } from "./stripe_720_full_fresh2520.mjs";
import { coupledRows } from "./stripe_720_coupled_pencils.mjs";

const packet=file("stripe-720-locked-41.json"), cert=packet.positive;
const old=file("stripe-720-full-progression-obstruction.json");
const prefix=JSON.parse(readFileSync(process.argv[2],"utf8"));
assert.equal(rosterDigest([...prefix].sort((a,b)=>a[0]-b[0])),file("stripe-720-full-fresh2520.json").ordinary_prefix_sha256);
const extension=file("cell-4011-720-third-mod11.json").stages.slice(0,old.stage_count).flatMap(s=>s.rows);
assert.equal(rosterDigest(extension),old.ordinary_extension_sha256);
const held=new Set(prefix.concat(file("stripe-720-cross-cell-134.json").rows,extension).map(r=>r[0]));
for(const r of outside.concat(conditional,fresh,coupledRows)) held.add(r[1]);
assert.equal(held.size,166289);
function bigintPow(a,e,p){let x=1n;for(;e;e/=2n){if(e%2n)x=x*a%p;a=a*a%p;}return x;}
function prime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true;}
const H=cert.step,q=41;assert.equal(H,14*1801800);assert.deepEqual(cert.anchor,[9,1]);
let E=1n;for(let u=q;u<=2000;u++)if(u!==59&&prime(u))E*=BigInt(u);
assert.equal(E,BigInt(cert.degree));
const X=BigInt(cert.root),M=BigInt(cert.multiplier),N=BigInt(cert.modulus),seen=new Set();
assert.deepEqual(cert.rows.map(r=>r[2]),Array.from({length:q+1},(_,i)=>i-1));
let product=1n;
for(const [p,h,d,m,x] of cert.rows) {
  assert(prime(p)&&!seen.has(p)&&!held.has(p));seen.add(p);product*=BigInt(p);
  const P=BigInt(p),D=BigInt(h),period=BigInt(H*q);
  assert.equal(H%h,0);assert.equal(bigintPow(2n,period,P),1n);assert.equal(bigintPow(3n,period,P),1n);
  assert.equal(M%P,BigInt(m));assert.equal(X%P,BigInt(x));assert.equal(bigintPow(BigInt(x),E,P),BigInt(m));
  const a=bigintPow(2n,D,P),b=bigintPow(3n,D,P);
  if(d<0){assert.equal(a,1n);assert.notEqual(b,1n);}else{assert.notEqual(a,1n);assert.equal(bigintPow(a,BigInt(d),P),b);}
  const U=Array.from({length:q},(_,i)=>bigintPow(2n,BigInt(9+H*i),P)*BigInt(m)%P);
  const V=Array.from({length:q},(_,j)=>bigintPow(3n,BigInt(1+H*j),P));
  for(let i=0;i<q;i++)for(let j=0;j<q;j++){
    const high=d<0?(1+H*j)%q:(9+H*i+d*(1+H*j))%q;
    assert.equal((U[i]*V[j]+1n)%P===0n,high===0);
  }
}
assert.equal(product,N);assert(X>=0n&&X<N&&M>=0n&&M<N);
for(let k=0;k<q;k++)for(let l=0;l<q;l++)assert(cert.rows.some(([,h,d])=>(d<0?l:k+d*l)%q===0));
console.log("The full degree and all 166289 previous phases survive; the 42-row pencil covers the square at step",H);
