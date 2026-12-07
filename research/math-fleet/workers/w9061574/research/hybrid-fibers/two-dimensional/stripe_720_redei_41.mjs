import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { outside, conditional } from "./stripe_720_whole_plane.mjs";
import { file, rosterDigest, fresh } from "./stripe_720_full_fresh2520.mjs";
import { coupledRows } from "./stripe_720_coupled_pencils.mjs";

const balanced=process.argv.includes("--balanced");
const cert=file(balanced?"stripe-720-redei-balanced-43.json":"stripe-720-redei-41.json");
const old=file("stripe-720-full-progression-obstruction.json");
const prefix=JSON.parse(readFileSync(process.argv[2],"utf8"));
assert.equal(rosterDigest([...prefix].sort((a,b)=>a[0]-b[0])),file("stripe-720-full-fresh2520.json").ordinary_prefix_sha256);
const extension=file("cell-4011-720-third-mod11.json").stages.slice(0,old.stage_count).flatMap(s=>s.rows);
assert.equal(rosterDigest(extension),old.ordinary_extension_sha256);
const held=new Set(prefix.concat(file("stripe-720-cross-cell-134.json").rows,extension).map(r=>r[0]));
for(const r of outside.concat(conditional,fresh,coupledRows))held.add(r[1]);
assert.equal(held.size,old.all);


function prime(n){if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true;}
function factors(n){const out=[];for(let d=2;d*d<=n;d++)if(n%d===0){out.push(d);while(n%d===0)n/=d;}if(n>1)out.push(n);return out;}
function pow(a,e,p){let z=1n;for(a%=p;e;e/=2n){if(e%2n)z=z*a%p;a=a*a%p;}return z;}
function inv(a,n){if(n===1n)return 0n;let x=(a%n+n)%n,y=n,u=1n,v=0n;
  while(y){const t=x/y;[x,y]=[y,x%y];[u,v]=[v,u-t*v];}
  assert.equal(x,1n);return (u%n+n)%n;}
const q=cert.q,w=cert.repeated_direction,Q=BigInt(q),H=BigInt(cert.H);
assert.equal(q,balanced?43:41);if(!balanced)assert.equal(w,3);assert.deepEqual([cert.k0,cert.l0],[9,1]);
const graph=[];
for(let a=0;a<q;a++){
  const A=BigInt(a),chi=pow(A,(Q-1n)/2n,Q);
  graph.push(Number(A*chi%Q));
}
const slopes=new Set();
for(let a=0;a<q;a++)for(let b=0;b<a;b++){
  const s=BigInt(graph[a]-graph[b])*inv(BigInt(a-b),Q);
  slopes.add(Number((s%Q+Q)%Q));
}
const determined=[...slopes].sort((a,b)=>a-b);
const form=graph.map((y,a)=>[1,a,(q-y)%q]).concat(determined.map(t=>[0,1,(q-t)%q]));
if(balanced){
  assert.deepEqual(form,cert.source_lines);
  const [a,b,c,d,e,f,g,h,i]=cert.transform;
  assert.notEqual((a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))%q,0);
}else assert.deepEqual(determined,cert.determined_slopes);
let oldDegree=1n;for(let p=41;p<=2000;p++)if(p!==59 && prime(p))oldDegree*=BigInt(p);
const degree=oldDegree/Q,hash=n=>createHash("sha256").update(String(n)).digest("hex");
assert.equal(hash(oldDegree),cert.old_degree_sha256);assert.equal(hash(degree),cert.new_degree_sha256);
assert.equal(old.degree_sha256,cert.old_degree_sha256);
const X=BigInt(cert.root_residue),M=BigInt(cert.multiplier_residue),N=BigInt(cert.crt_modulus);
const seen=new Set(),lines=new Set(),F=1536n;
let product=1n;
for(const [p,h,d,c,kind,arg,m,x] of cert.rows){
  assert(prime(p) && !seen.has(p) && !held.has(p));seen.add(p);product*=BigInt(p);
  assert(!lines.has([d,c].join(",")));lines.add([d,c].join(","));
  const P=BigInt(p),D=BigInt(h),e=q*h,E=BigInt(e);assert.equal(H%D,0n);
  assert.equal(pow(2n,E,P),1n);assert.equal(pow(3n,E,P),1n);
  for(const t of factors(e))assert(pow(2n,E/BigInt(t),P)!==1n || pow(3n,E/BigInt(t),P)!==1n);
  const e2=pow(2n,D,P),e3=pow(3n,D,P);
  if(d===-1){assert.equal(e2,1n);assert.notEqual(e3,1n);}
  else{assert.notEqual(e2,1n);assert.equal(pow(e2,BigInt(d),P),e3);}
  if(balanced){
    assert.equal(kind,"projective");assert(arg>=0 && arg<form.length);
    const [i,j,k]=form[arg],mat=cert.transform,component=t=>(mat[t]*i+mat[t+1]*j+mat[t+2]*k)%q;
    const a=component(0),b=component(3),z=component(6);
    assert(a||b);
    const expectedD=a?Number(BigInt(b)*inv(BigInt(a),Q)%Q):-1;
    const expectedC=Number(BigInt((q-z)%q)*inv(BigInt(a||b),Q)%Q);
    assert.deepEqual([d,c],[expectedD,expectedC]);
  }else if(kind==="graph"){
    assert(arg>=0 && arg<q);
    if(arg===0)assert.deepEqual([d,c],[-1,0]);
    else{
      const iv=Number(inv(BigInt(arg),Q));
      assert.deepEqual([d,c],[(w+iv)%q,graph[arg]*iv%q]);
    }
  }else{assert.equal(kind,"ordinate");assert(slopes.has(arg));assert.deepEqual([d,c],[w,arg]);}
  const lo=pow(F,Q*inv(Q,D),P),hi=pow(d===-1?e3:e2,BigInt(c)*inv(D,Q)%Q,P);
  assert.equal((P-inv(lo*hi,P))%P,BigInt(m));assert.equal(pow(BigInt(x),degree,P),BigInt(m));
  assert.equal(X%P,BigInt(x));assert.equal(M%P,BigInt(m));
}
assert.equal(product,N);assert(X>=0n && X<N && M>=0n && M<N);
assert.equal(seen.size,q+slopes.size);
let maximum=0;const histogram={};
for(let k=0;k<q;k++)for(let l=0;l<q;l++){
  let hits=0;
  for(const [, ,d,c] of cert.rows)if((d===-1?l:(k+d*l)%q)===c)hits++;
  assert(hits>0);maximum=Math.max(maximum,hits);histogram[hits]=(histogram[hits]??0)+1;
}
assert.deepEqual(histogram,cert.high_cover_multiplicity);
if(balanced){
  const usage=Array(q+1).fill(0);for(const row of cert.rows)usage[row[2]+1]++;
  assert.deepEqual(usage,cert.normal_usage);assert(Math.max(...usage)<=3);
}
assert.equal(maximum,cert.maximum_concurrence);assert.equal(seen.size-maximum,cert.minimum_offcenter);
console.log("All",q*q,"affine points are covered by",seen.size,"actual fresh primes. No center is incident",
  "to more than",maximum,"lines; each misses at least",cert.minimum_offcenter,"active lines.");
