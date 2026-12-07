import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { outside, conditional } from "./stripe_720_whole_plane.mjs";
import { file, rosterDigest, fresh } from "./stripe_720_full_fresh2520.mjs";
import { coupledRows } from "./stripe_720_coupled_pencils.mjs";

const cert=file("stripe-720-mixed-pencil-41-43.json");
const old=file("stripe-720-full-progression-obstruction.json");
const prefix=JSON.parse(readFileSync(process.argv[2],"utf8"));
assert.equal(rosterDigest([...prefix].sort((a,b)=>a[0]-b[0])),file("stripe-720-full-fresh2520.json").ordinary_prefix_sha256);
const extension=file("cell-4011-720-third-mod11.json").stages.slice(0,old.stage_count).flatMap(s=>s.rows);
assert.equal(rosterDigest(extension),old.ordinary_extension_sha256);
const held=new Set(prefix.concat(file("stripe-720-cross-cell-134.json").rows,extension).map(r=>r[0]));
for(const r of outside.concat(conditional,fresh,coupledRows))held.add(r[1]);
assert.equal(held.size,cert.old_count);

function factors(n){
  const out=[];
  for(let p=2;p*p<=n;p++)if(n%p===0){out.push(p);while(n%p===0)n/=p;}
  if(n>1)out.push(n);return out;
}
function prime(n){return n>=2 && factors(n).length===1 && factors(n)[0]===n;}
function pow(a,e,p){let z=1n;for(a%=p;e;e/=2n){if(e%2n)z=z*a%p;a=a*a%p;}return z;}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function inv(a,n){
  if(n===1n)return 0n;
  let x=(a%n+n)%n,y=n,u=1n,v=0n;
  while(y){const w=x/y;[x,y]=[y,x%y];[u,v]=[v,u-w*v];}
  assert.equal(x,1n);return (u%n+n)%n;
}
let degree=1n;
for(let q=41;q<=2000;q++)if(q!==59 && prime(q))degree*=BigInt(q);
assert.equal(createHash("sha256").update(String(degree)).digest("hex"),cert.degree_sha256);
assert.equal(cert.degree_sha256,old.degree_sha256);
const H=BigInt(cert.H),X=BigInt(cert.root_residue),N=BigInt(cert.root_modulus);
const [k,l]=cert.center,F=2n**BigInt(k)*3n**BigInt(l);
let product=1n,basis=[1n,0n,1n];const seen=new Set(),found=[new Set(),new Set()];
for(const row of cert.records){
  const {p,e,h,high,low,m,x}=row;
  assert(prime(p)&&!held.has(p)&&!seen.has(p));seen.add(p);
  const P=BigInt(p),E=BigInt(e),D=BigInt(h),Q=BigInt(e/h);
  product*=P;
  assert.equal(E,D*high.reduce((a,[q])=>a*BigInt(q),1n));
  assert.equal(gcd(D,Q),1n);assert.equal(H%D,0n);
  assert.equal(pow(2n,E,P),1n);assert.equal(pow(3n,E,P),1n);
  for(const s of factors(e))assert(pow(2n,E/BigInt(s),P)!==1n||pow(3n,E/BigInt(s),P)!==1n);
  for(const [q,d]of high){
    assert(q===cert.first||q===cert.second);
    const u=pow(2n,E/BigInt(q),P),v=pow(3n,E/BigInt(q),P);
    if(d===-1){assert.equal(u,1n);assert.notEqual(v,1n);}
    else{assert(d>=0 && d<q);assert.notEqual(u,1n);assert.equal(pow(u,BigInt(d),P),v);}
    if(high.length===1)found[q===cert.first?0:1].add(d);
  }
  const target=pow(F,Q*inv(Q,D),P),expected=(P-inv(target,P))%P;
  assert.equal(BigInt(m),expected);assert.equal(pow(BigInt(x),degree,P),expected);
  assert.equal(X%P,BigInt(x));
  const u=pow(2n,Q,P),v=pow(3n,Q,P);let g=v;
  for(let i=0;factors(h).some(q=>pow(g,D/BigInt(q),P)===1n);i++){
    assert(i<h);g=g*u%P;
  }
  assert.equal(pow(g,BigInt(low[0]),P),u);assert.equal(pow(g,BigInt(low[1]),P),v);
  const [f,s,t]=basis,A=BigInt(low[0])*f,B=BigInt(low[0])*s+BigInt(low[1])*t;
  const a=gcd(A,D),b=gcd(B,a),z=D/a,y=a/b,off=z===1n?0n:((-(B/b)*inv(A/a,z))%z+z)%z;
  basis=[f*z,(f*off+s*y)%(f*z),t*y];
}
assert.equal(product,N);assert(X>=0n && X<N);
assert.deepEqual(basis.map(String),cert.low_basis);
assert.equal(String(basis[0]*basis[2]),cert.low_index);
const qs=[cert.first,cert.second];
for(let i=0;i<2;i++){
  const absent=[];for(let d=-1;d<qs[i];d++)if(!found[i].has(d))absent.push(d);
  assert.deepEqual(absent,[cert.omitted[i]]);
  assert.equal(qs[i]-1,cert.single_high_missed[i]);
}
for(let d=-1;d<qs[0];d++)for(let e=-1;e<qs[1];e++){
  assert(cert.records.some(row=>row.high.every(([q,v])=>v===(q===qs[0]?d:e))));
}
assert.equal(cert.mixed_high_repaired,(qs[0]-1)*(qs[1]-1));
console.log("Verified",seen.size,"new compatible primes. The mixed divisor covers the",
  cert.mixed_high_repaired,"high pairs left by the two selected single-coordinate pencils on period",cert.H);
