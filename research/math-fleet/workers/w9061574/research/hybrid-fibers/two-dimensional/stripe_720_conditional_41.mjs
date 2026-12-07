import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { outside, conditional } from "./stripe_720_whole_plane.mjs";
import { file, rosterDigest, fresh } from "./stripe_720_full_fresh2520.mjs";
import { coupledRows } from "./stripe_720_coupled_pencils.mjs";
const reuseOnly=process.argv.includes("--reuse-only");
const cert=file(reuseOnly?"stripe-720-conditional-41-reused.json":"stripe-720-conditional-41.json"), prior=file("stripe-720-incomplete-pencil-41.json");
const old=file("stripe-720-full-progression-obstruction.json");
const prefix=JSON.parse(readFileSync(process.argv[2],"utf8"));
assert.equal(rosterDigest([...prefix].sort((a,b)=>a[0]-b[0])),file("stripe-720-full-fresh2520.json").ordinary_prefix_sha256);
const extension=file("cell-4011-720-third-mod11.json").stages.slice(0,old.stage_count).flatMap(s=>s.rows);
assert.equal(rosterDigest(extension),old.ordinary_extension_sha256);
const held=new Set(prefix.concat(extension,file("stripe-720-cross-cell-134.json").rows).map(r=>r[0]));
for(const r of outside.concat(conditional,fresh,coupledRows))held.add(r[1]);assert.equal(held.size,old.all);
function prime(n){if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true;}
function factors(n){const ds=[];for(let d=2;d*d<=n;d++)if(n%d===0){ds.push(d);while(n%d===0)n/=d;}if(n>1)ds.push(n);return ds;}
function pow(a,e,p){let z=1n;for(a%=p;e;e/=2n){if(e%2n)z=z*a%p;a=a*a%p;}return z;}
function inv(a,n){if(n===1n)return 0n;let x=(a%n+n)%n,y=n,u=1n,v=0n;while(y){const k=x/y;[x,y]=[y,x%y];[u,v]=[v,u-k*v];}assert.equal(x,1n);return(u%n+n)%n;}
assert.deepEqual([cert.q,cert.H,cert.k0,cert.l0,cert.period,cert.source_rows],[41,3603600,9,1,82,91]);
const {rows,affine_logs:logs,H}=cert, X=BigInt(cert.root_residue),M=BigInt(cert.multiplier_residue),A=BigInt(cert.crt_modulus);
const Q=41n;let D=1n;
for(let t=41;t<=2000;t++)if(t!==59&&prime(t))D*=BigInt(t);
const sha=n=>createHash("sha256").update(String(n)).digest("hex");
assert.equal(sha(D),cert.old_degree_sha256);assert.equal(cert.old_degree_sha256,old.degree_sha256);
D/=Q;assert.equal(sha(D),cert.new_degree_sha256);
assert.equal(rows.length,reuseOnly?91:93);let product=1n;
for(let i=0;i<rows.length;i++){
  const [p,h,d,c,mask,cut,m,x]=rows[i],[p2,g,a,b,z,e]=logs[i],P=BigInt(p),E=BigInt(e),L=BigInt(h);
  assert.equal(p2,p);assert.equal(e,41*h);assert(prime(p)&&!held.has(p));held.add(p);product*=P;
  if(i<91)assert.deepEqual([p,h,d],prior.rows[i].slice(0,3));
  assert.equal(2*H%h,0);assert.equal(mask,H%h===0?0:a%2+2*(b%2));assert(cut===0||(cut===1&&mask!==0));
  assert.equal(pow(BigInt(g),E,P),1n);for(const t of factors(e))assert.notEqual(pow(BigInt(g),E/BigInt(t),P),1n);
  assert.equal(pow(BigInt(g),BigInt(a),P),2n);assert.equal(pow(BigInt(g),BigInt(b),P),3n);
  assert.equal((pow(BigInt(g),BigInt(z),P)*BigInt(m)+1n)%P,0n);
  const high2=pow(2n,L,P),high3=pow(3n,L,P);
  if(d<0){assert.equal(high2,1n);assert.notEqual(high3,1n);}else{assert.notEqual(high2,1n);assert.equal(pow(high2,BigInt(d),P),high3);}
  const u=cut&&(mask&1)?1:0,v=cut&&!u?1:0;
  const F=pow(2n,BigInt(9+H*u),P)*pow(3n,BigInt(1+H*v),P);
  const lo=pow(F,Q*inv(Q,L),P),hi=pow(d<0?high3:high2,BigInt(c)*inv(L,Q)%Q,P);
  assert.equal(P-inv(lo*hi,P),BigInt(m));assert.equal(pow(BigInt(x),D,P),BigInt(m));
  assert.equal(M%P,BigInt(m));assert.equal(X%P,BigInt(x));
}
assert.equal(product,A);assert(M>=0n&&M<A&&X>=0n&&X<A);
const hist={},oldHoles=[],essential=new Set();
for(let k=0;k<41;k++)for(let l=0;l<41;l++){
  let high=[];for(let j=0;j<rows.length;j++){const [, ,d,c]=rows[j];if((d<0?l:(k+d*l)%41)===c)high.push(j);}
  if(high.length===1)essential.add(high[0]);
  for(let u=0;u<2;u++)for(let v=0;v<2;v++){
    const list=high.filter(i=>{const m=rows[i][4];return((m%2)*u+(m>>1)*v)%2===rows[i][5];});
    assert(list.length);hist[list.length]=(hist[list.length]??0)+1;
    if(list.every(i=>i>=91))oldHoles.push([u,v,k,l]);
  }
}
const key=r=>((r[0]*2+r[1])*41+r[2])*41+r[3];oldHoles.sort((a,b)=>key(a)-key(b));
assert.deepEqual(oldHoles,cert.before_repairs);assert.deepEqual(hist,cert.high_low_multiplicities);
const ids=[...essential].sort((a,b)=>a-b);assert.equal(ids.length,reuseOnly?79:78);assert.deepEqual(ids,cert.essential_rows);
assert(ids.every(i=>rows[i][4]===0));assert.deepEqual(lowLattice(ids.map(i=>logs[i]),41),cert.essential_low_lattice);
assert.deepEqual(cert.essential_low_lattice,[String(H),"0",String(H),String(H*H)]);
for(let i=0;i<82;i++)for(let j=0;j<82;j++){
  const k=9+H*i,l=1+H*j;assert(logs.some(([, ,a,b,z,e])=>(a*k+b*l-z)%e===0));
}
console.log("All 6,724 states pass with",rows.length,"primes. Before any additional suppliers the 91 slots leave",oldHoles.length,"holes.");
if(reuseOnly)assert.equal(cert.crt_modulus,prior.crt_modulus);
console.log("Exactly",ids.length,"indispensable high lines force the low lattice",cert.essential_low_lattice.slice(0,3));
function lowLattice(rows,q){let A=1n,B=0n,C=1n;function gcd(a,b){while(b)[a,b]=[b,a%b];return a}function inv(a,n){if(n===1n)return 0n;let x=a%n,y=n,u=1n,v=0n;while(y){const k=x/y;[x,y]=[y,x%y];[u,v]=[v,u-k*v];}if(x!==1n)throw Error();return(u%n+n)%n}for(const [p,g,a0,b0,z,e]of rows){const a=BigInt(a0),b=BigInt(b0),h=BigInt(e/q),u=a*A,v=a*B+b*C,G=gcd(h,u),w=G/gcd(G,v),Z=h/G,s=(Z-v*w/G%Z*inv(u/G,Z)%Z)%Z;B=(A*s+B*w)%(A*Z);A*=Z;C*=w;}return [String(A),String(B),String(C),String(A*C)]}
