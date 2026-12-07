import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { outside, conditional } from "./stripe_720_whole_plane.mjs";
import { file, rosterDigest, fresh } from "./stripe_720_full_fresh2520.mjs";
import { coupledRows } from "./stripe_720_coupled_pencils.mjs";

const cert=file("stripe-720-incomplete-pencil-41.json");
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
const q=cert.q,Q=BigInt(q),H=BigInt(cert.H);
assert.equal(q,41);assert.equal(H,7207200n);assert.deepEqual([cert.k0,cert.l0],[9,1]);
let oldDegree=1n;for(let p=41;p<=2000;p++)if(p!==59 && prime(p))oldDegree*=BigInt(p);
const degree=oldDegree/Q,hash=n=>createHash("sha256").update(String(n)).digest("hex");
assert.equal(hash(oldDegree),cert.old_degree_sha256);assert.equal(hash(degree),cert.new_degree_sha256);
assert.equal(old.degree_sha256,cert.old_degree_sha256);
const X=BigInt(cert.root_residue),M=BigInt(cert.multiplier_residue),N=BigInt(cert.crt_modulus);
const seen=new Set(),lines=new Set(),F=1536n;
const latticeRows=[];let index=0,product=1n;
for(const [p,h,d,c,kind,arg,m,x] of cert.rows){
  assert(prime(p) && !seen.has(p) && !held.has(p));seen.add(p);product*=BigInt(p);
  assert(!lines.has([d,c].join(",")));lines.add([d,c].join(","));
  const P=BigInt(p),D=BigInt(h),e=q*h,E=BigInt(e);assert.equal(H%D,0n);
  assert.equal(pow(2n,E,P),1n);assert.equal(pow(3n,E,P),1n);
  for(const t of factors(e))assert(pow(2n,E/BigInt(t),P)!==1n || pow(3n,E/BigInt(t),P)!==1n);
  const e2=pow(2n,D,P),e3=pow(3n,D,P);
  if(d===-1){assert.equal(e2,1n);assert.notEqual(e3,1n);}
  else{assert.notEqual(e2,1n);assert.equal(pow(e2,BigInt(d),P),e3);}
  assert.equal(kind, c ? "repair" : "center");
  const [g,a,b]=cert.low_log_data[index++].map(BigInt);
  assert.equal(pow(g,E,P),1n);
  for(const t of factors(e))assert.notEqual(pow(g,E/BigInt(t),P),1n);
  assert.equal(pow(g,a,P),2n);assert.equal(pow(g,b,P),3n);
  latticeRows.push([p,Number(g),Number(a),Number(b),0,e]);
  const lo=pow(F,Q*inv(Q,D),P),hi=pow(d===-1?e3:e2,BigInt(c)*inv(D,Q)%Q,P);
  assert.equal((P-inv(lo*hi,P))%P,BigInt(m));assert.equal(pow(BigInt(x),degree,P),BigInt(m));
  assert.equal(X%P,BigInt(x));assert.equal(M%P,BigInt(m));
}
assert.equal(product,N);assert(X>=0n && X<N && M>=0n && M<N);

let maximum=0;const histogram={};
for(let k=0;k<q;k++)for(let l=0;l<q;l++){
  let hits=0;
  for(const [, ,d,c] of cert.rows)if((d===-1?l:(k+d*l)%q)===c)hits++;
  assert(hits>0);maximum=Math.max(maximum,hits);histogram[hits]=(histogram[hits]??0)+1;
}
assert.deepEqual(histogram,cert.high_cover_multiplicity);
assert.equal(maximum,cert.maximum_concurrence);
assert.equal(seen.size-maximum,cert.minimum_offcenter);
assert.equal(seen.size,91);
const source=cert.rows;
const present=new Set(source.map(r=>r[2]));
const absent=[-1,...Array.from({length:q},(_,i)=>i)].filter(d=>!present.has(d));
assert.deepEqual(absent,cert.missing_directions);
for(const d of present)assert(source.some(r=>r[2]===d&&r[3]===0));
for(let i=0;i<source.length;i++){
  const [k,l]=cert.private_high_points[i];
  const hits=source.map(([, ,d,c],j)=>(d<0?l:(k+d*l)%q)===c?j:-1).filter(j=>j>=0);
  assert.deepEqual(hits,[i]);
}
const hnf=lattice(latticeRows,q);
assert.deepEqual(hnf,cert.low_lattice_hnf);
assert.deepEqual(hnf,[String(H),"0",String(H),String(H*H)]);
console.log("Checked 91 private line witnesses and all 1,681 high points over the (9,1) low fiber.");
console.log("The low equations have exact lattice HNF",hnf.slice(0,3).join(", "));
console.log("Every other low fiber modulo 7,207,200 contains a point missed by these 91 rows.");

function lattice(rs,q){let A=1n,B=0n,C=1n;function gcd(x,y){while(y)[x,y]=[y,x%y];return x;}function inv(a,n){if(n===1n)return 0n;let x=a%n,y=n,u=1n,v=0n;while(y){let t=x/y;[x,y]=[y,x%y];[u,v]=[v,u-t*v];}if(x!==1n)throw Error();return(u%n+n)%n}for(const row of rs){const a=BigInt(row[2]),b=BigInt(row[3]),h=BigInt(row[5]/q),u=a*A,v=a*B+b*C,g=gcd(h,u),w=g/gcd(g,v),z=h/g,shift=(z-v*w/g%z*inv(u/g,z)%z)%z;B=(A*shift+B*w)%(A*z);A*=z;C*=w;}return [String(A),String(B),String(C),String(A*C)]}
