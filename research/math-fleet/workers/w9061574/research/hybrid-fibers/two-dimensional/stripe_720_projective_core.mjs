import assert from "node:assert/strict";
import { pow, primary } from "./stripe_720_whole_plane.mjs";
import { file, gcd } from "./stripe_720_full_fresh2520.mjs";
import { rows, residualWeights } from "./stripe_720_ordinary_change_budget.mjs";

const cert=file("stripe-720-projective-obstruction.json"),core=file("stripe-720-ordinary-direction-core.json");
const T=core.T,Q=2**32,S=1n<<64n;
assert.equal(T,2520);
const frozen=rows.filter(r=>r[1]<=core.order_cutoff);
const {weight,denominator,total}=residualWeights(T,frozen);
assert.equal(String(total),core.total);
const tables=new Map();
function table(h){
  if(tables.has(h))return tables.get(h);
  const n=new Uint32Array(h*h),w=new Float64Array(h*h);
  for(let k=0;k<T;k++)for(let l=0;l<T;l++){
    const x=weight[k*T+l];if(x>0){const i=(k%h)*h+l%h;n[i]++;w[i]+=x;}
  }
  const a=[n,w];tables.set(h,a);return a;
}
function cost(p,e,low){
  const h=gcd(T,low);
  if(h>420)return (S+BigInt(low)-1n)/BigInt(low);
  const x=pow(2,e/h,p),y=pow(3,e/h,p),ds=primary.filter(q=>h%q===0);
  let g=y;
  for(let i=0;ds.some(q=>pow(g,h/q,p)===1);i++){assert(i<h);g=g*x%p;}
  let a=-1,b=-1,v=1;
  for(let i=0;i<h;i++){if(v===x)a=i;if(v===y)b=i;v=v*g%p;}
  assert(a>=0 && b>=0);assert.equal(v,1);
  const [n,w]=table(h),nc=new Uint32Array(h),wc=new Float64Array(h);
  for(let k=0;k<h;k++)for(let l=0;l<h;l++){
    const c=(a*k+b*l)%h;nc[c]+=n[k*h+l];wc[c]+=w[k*h+l];
  }
  let best=0;const cap=Math.floor((Q+low/h-1)/(low/h));
  for(let j=0;j<h;j++){
    assert(Number.isSafeInteger(wc[j]));best=Math.max(best,Math.min(nc[j]*cap,wc[j]));
  }
  assert(Number.isSafeInteger(best));return (S*BigInt(best)+denominator-1n)/denominator;
}
let spent=0n;for(const [p,e,h]of cert.matching_rows)spent+=cost(p,e,h);
assert.equal(String(spent),cert.projected.matching_on_core_units64);
assert.deepEqual(core.margin,cert.projected.initial_low);
const [n,d]=core.margin.map(BigInt),a=n*S-d*spent,b=d*S,g=gcd(a,b);
assert(a>0n);assert.deepEqual([String(a/g),String(b/g)],cert.projected.remaining);
console.log("With only",core.fixed_phases.length,"coarse ordinary phases held, all permitted fibers",
  "through",cert.cutoff,"leave positive low margin",cert.projected.remaining.join("/"));
