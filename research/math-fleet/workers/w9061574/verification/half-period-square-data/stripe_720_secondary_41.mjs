import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { outside, conditional } from "./stripe_720_whole_plane.mjs";
import { file, rosterDigest, fresh } from "./stripe_720_full_fresh2520.mjs";
import { coupledRows } from "./stripe_720_coupled_pencils.mjs";

const cert=file("stripe-720-secondary-41.json");
const old=file("stripe-720-full-progression-obstruction.json");
const prefix=JSON.parse(readFileSync(process.argv[2],"utf8"));
assert.equal(rosterDigest([...prefix].sort((a,b)=>a[0]-b[0])),file("stripe-720-full-fresh2520.json").ordinary_prefix_sha256);
const extension=file("cell-4011-720-third-mod11.json").stages.slice(0,old.stage_count).flatMap(s=>s.rows);
assert.equal(rosterDigest(extension),old.ordinary_extension_sha256);
const held=new Set(prefix.concat(file("stripe-720-cross-cell-134.json").rows,extension).map(r=>r[0]));
for(const r of outside.concat(conditional,fresh,coupledRows)) held.add(r[1]);
assert.equal(held.size,166289);
function replay(cert,held) {
  function check(test,message) { if(!test) throw Error(message); }
  function same(x,y) { check(JSON.stringify(x)===JSON.stringify(y),"record mismatch"); }
  function prime(p) { if(p<2)return false; for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true; }
  function pow(a,n,P) {let x=1n;for(a%=P;n;n/=2n){if(n%2n)x=x*a%P;a=a*a%P;}return x;}
  const {H,q}=cert, stride=2*H*q;
  check(H===1801800&&q===41,"period");same(cert.anchor,[9,1]);
  const lift=(offset,b,j)=>{const a=offset+b*H;for(let i=0;i<q;i++)if((a+2*H*i)%q===j)return a+2*H*i;throw Error("CRT representative");};
  const xs=Array.from({length:2},(_,b)=>Array.from({length:q},(_,j)=>lift(9,b,j)));
  const ys=Array.from({length:2},(_,b)=>Array.from({length:q},(_,j)=>lift(1,b,j)));
  let E=1n;for(let s=43;s<=2000;s++)if(s!==59&&prime(s))E*=BigInt(s);
  const X=BigInt(cert.root),M=BigInt(cert.multiplier),N=BigInt(cert.modulus);
  const ids=new Set;let product=1n;
  function verifyRow(p,h,d,m,x) {
    check(prime(p)&&!ids.has(p)&&!held.has(p),"invalid or allocated prime "+p);ids.add(p);
    const P=BigInt(p),e=q*h;
    check(M%P===BigInt(m)&&X%P===BigInt(x)&&pow(BigInt(x),E,P)===BigInt(m),"inconsistent CRT root");product*=P;
    const two=pow(2n,BigInt(h),P),three=pow(3n,BigInt(h),P);
    check(pow(two,41n,P)===1n&&pow(three,41n,P)===1n,"bad joint period");
    check(d<0?(two===1n&&three!==1n):(two!==1n&&pow(two,BigInt(d),P)===three),"bad normal");
    let z=e;const primitive=t=>check(pow(2n,BigInt(e/t),P)!==1n||pow(3n,BigInt(e/t),P)!==1n,"order not exact");
    for(let r=2;r*r<=z;r++)if(z%r===0){primitive(r);while(z%r===0)z/=r;}
    if(z>1)primitive(z);return P;
  }
  const counts=new Uint8Array(4*q*q);
  for(const [p,h,d,mask,c,b,m,x] of cert.base_rows) {
    const P=verifyRow(p,h,d,m,x);
    check(pow(2n,BigInt(stride),P)===1n&&pow(3n,BigInt(stride),P)===1n,"base periodicity");
    const xx=xs.map(a=>a.map(k=>pow(2n,BigInt(k),P)*BigInt(m)%P));
    const yy=ys.map(a=>a.map(l=>pow(3n,BigInt(l),P)));
    for(let s=0;s<4;s++)for(let k=0;k<q;k++)for(let l=0;l<q;l++){
      const hit=(xx[s%2][k]*yy[s>>1][l]+1n)%P===0n;
      const affine=((mask%2*(s%2)+(mask>>1)*(s>>1))%2===b)&&(d<0?l:(k+d*l)%q)===c;
      check(hit===affine,"line disagrees with modular arithmetic");if(hit)counts[(s*q+k)*q+l]++;
    }
  }
  const gaps=[],hist={};for(let s=0;s<4;s++)for(let k=0;k<q;k++)for(let l=0;l<q;l++){
    const n=counts[(s*q+k)*q+l];hist[n]=(hist[n]??0)+1;if(!n)gaps.push([s,k,l]);
  }
  same(hist,cert.base_multiplicities);same(gaps,cert.repairs.map(r=>r.hole));
  let secondaryCells=0;
  for(const {hole:[s,k,l],secondary:v,rows} of cert.repairs) {
    check(v===2||v===3,"unexpected secondary coordinate");
    const K=xs[s%2][k],L=ys[s>>1][l],hits=new Uint8Array(v*v);
    for(let j=0;j<rows.length;j++){
      const [p,h,d,normal,m,x]=rows[j],P=verifyRow(p,h,d,m,x);
      check(pow(2n,BigInt(stride*v),P)===1n&&pow(3n,BigInt(stride*v),P)===1n,"secondary periodicity");
      for(let a=0;a<v;a++)for(let b=0;b<v;b++){
        const lhs=BigInt(m)*pow(2n,BigInt(K+stride*a),P)*pow(3n,BigInt(L+stride*b),P);
        const hit=(lhs+1n)%P===0n;
        check(hit===((normal===v?b:(a+normal*b)%v)===j),"secondary line disagrees");
        if(hit)hits[a*v+b]++;
      }
    }
    check(hits.every(n=>n===1),"secondary cover not a partition");secondaryCells+=v*v;
  }
  check(N===product&&X>=0n&&X<N&&M>=0n&&M<N,"combined CRT");
  return {step:H,baseRows:cert.base_rows.length,baseStates:4*q*q,coarseHoles:gaps.length,secondaryCells,distinctPrimes:ids.size,modulusDigits:String(N).length};
}
console.log(replay(cert,held));
