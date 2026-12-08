// Direct positive subset enumeration for three specified support sizes in the 453m certificate.
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import vm from "node:vm";

function binom(n, k) {
  if (k < 0 || k > n) return 0n;
  k = Math.min(k, n-k);
  let z = 1n;
  for (let j = 1; j <= k; ++j) z = z*BigInt(n-j+1)/BigInt(j);
  return z;
}

function factorial(n) {
  let z=1n;
  for (let j=2;j<=n;++j) z*=BigInt(j);
  return z;
}

function gcd(a,b) {
  while (b) [a,b]=[b,a%b];
  return a;
}

function order(S) {
  const triangular = n => n*(n-1)/2;
  const bound = 453*(triangular(S-2)+3);
  let lo=0, hi=1;
  while (triangular(4*hi-1)+2<bound) hi*=2;
  while (hi-lo>1) {
    const mid=Math.floor((lo+hi)/2);
    if (triangular(4*mid-1)+2<bound) lo=mid; else hi=mid;
  }
  return lo;
}

// Each row k is [(1+X)^d-1]^k, truncated after degree r. Adjacent
// rows are obtained using only the ordinary product of positive polynomials.
function labelPowers(d, r, maxLabels) {
  const label = Array.from({length:d+1},(_,j)=>binom(d,j));
  label[0]=0n;
  const rows=[Array(r+1).fill(0n)];
  rows[0][0]=1n;
  for (let k=1;k<=maxLabels;++k) {
    const before=rows[k-1], next=Array(r+1).fill(0n);
    for (let t=k-1;t<=Math.min(r-1,d*(k-1));++t) {
      if (before[t]===0n) continue;
      for (let j=1;j<=Math.min(d,r-t);++j) next[t+j]+=before[t]*label[j];
    }
    rows.push(next);
  }
  return rows;
}

function positiveRole(S) {
  const E=74, q=order(S), r=Math.ceil(S/2), M=6*q+E;
  let P=95n*15625n*BigInt(S), Q=100n*102024n*BigInt(4*q-S);
  const h=gcd(P,Q); P/=h; Q/=h;
  if (!(q>E+r && 3*q>10*E+9*r && P>0n && P<Q)) throw Error("parameter hypotheses");
  const I=Math.min(q-E,r), J=Math.min(E,r);
  const six=labelPowers(6,r,I), seven=labelPowers(7,r,J);
  const sixChoices=Array.from({length:I+1},(_,i)=>binom(q-E,i));
  const sevenChoices=Array.from({length:J+1},(_,j)=>binom(E,j));
  const exactByLabels=Array(r+1).fill(0n);
  for (let i=0;i<=I;++i) {
    for (let j=0;j<=Math.min(J,r-i);++j) {
      let ways=0n;
      const minDegree=Math.max(i,r-7*j), maxDegree=Math.min(6*i,r-j);
      for (let d=minDegree;d<=maxDegree;++d) ways+=six[i][d]*seven[j][r-d];
      exactByLabels[i+j]+=ways*sixChoices[i]*sevenChoices[j];
    }
  }
  // Removing the occupancy weight gives every r-element subset of M slots.
  if (exactByLabels.reduce((a,b)=>a+b,0n)!==binom(M,r)) throw Error("slot subset count");
  const role=Array(16).fill(0n), fac=factorial(r);
  for(let k=0;k<=r;k++) role[k%16]+=fac*exactByLabels[k]*P**BigInt(k)*Q**BigInt(r-k);
  return {S,q,r,M,P,Q,role};
}

function cyclic(x,y) {
  const out=Array(16).fill(0n);
  for(let i=0;i<16;++i) for(let j=0;j<16;++j) out[(i+j)%16]+=x[i]*y[j];
  return out;
}

function margin({S,q,r,M,P,Q,role}) {
  const two=cyclic(role,role), four=cyclic(two,two);
  let weighted=0n;
  for(let j=0;j<16;++j) {
    const distance=(S-j)%16;
    weighted+=four[j]*P**BigInt(distance)*Q**BigInt(15-distance);
  }
  // Each role entry is scaled by r! Q^r. The four-role count is
  // divided by choose(M,r)^3 and tilted by (Q/P)^S.
  const coeffScale=factorial(r)*Q**BigInt(r);
  const denseN=weighted*Q**BigInt(S);
  const denseD=Q**15n*P**BigInt(S)*coeffScale**4n*binom(M,r)**3n;
  const pairN=2n*BigInt(30*q+12*74)**2n, pairD=BigInt(M)*BigInt(M-1);
  const den=denseD*pairD;
  const num=76n*den-denseN*pairD-pairN*denseD;
  if (num<=0n) throw Error("nonpositive slack");
  return Number(1000000n*num/den);
}

const sourcePath=process.argv[2];
if (process.argv.length!==3) throw Error("usage: node check-453-samples.mjs <upstream far476.mjs>");
const source=readFileSync(sourcePath);
const gitBlob=createHash("sha1").update("blob "+source.length+"\0").update(source).digest("hex");
assert.equal(gitBlob,"8c54a856e1b26fe737f0cb95d02aee8e7dfea5c1");
const original=source.toString("utf8");
const start=original.indexOf("const chooseSix"), stop=original.indexOf("const summary=[]");
assert.ok(start>=0 && stop>start);
// Execute the immutable reference's original functions, without its all-row driver.
// Both coefficient vectors being compared are from separate mathematical methods.
const reference=vm.runInNewContext(
  "const ratio=453,extra=74,tilt=95,period=16,samples=[86,224,360,362];\n"+
  original.slice(start,stop)+"\ncheck;", {assert});
const result=[];
for(const S of [86,360,362]) {
  const a=positiveRole(S), ref=reference(S), m=margin(a);
  assert.equal(a.q,ref.q);
  assert.equal(m,ref.slack);
  assert.equal(a.role.length,16);
  for(let j=0;j<16;++j) assert.equal(a.role[j],ref.roles[j]);
  result.push({S,q:a.q,r:a.r,M:a.M,P:String(a.P),Q:String(a.Q),marginMillionths:m,role:a.role.map(String)});
}
const retained=JSON.parse(readFileSync(new URL("./samples-453.json",import.meta.url),"utf8"));
assert.deepEqual(result,retained);
console.log(JSON.stringify(result.map(({role,...row})=>({...row,matchingComponents:role.length})),null,2));
