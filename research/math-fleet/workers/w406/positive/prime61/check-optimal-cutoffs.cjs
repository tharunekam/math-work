"use strict";

const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const assert = require("node:assert/strict");
const record = require("./nine-optimal-cutoffs.json");

function prime(q) {
  if (!Number.isSafeInteger(q) || q < 2) return false;
  for (let d=2; d*d<=q; ++d) if (q%d===0) return false;
  return true;
}

function lowerBound(state, target, proof) {
  const B = 2n * 3n**BigInt(state.c+1) * state.X.reduce((v,f)=>v*BigInt(f),1n);
  const residual = B-BigInt(state.D);
  assert(residual>0n);
  assert.equal(proof.target,target-1);
  const m = 2**proof.mersenne_exponent-1;
  assert(prime(m) && m>=proof.target && ![23,137,547].includes(m));
  let num=8n, den=3n*(BigInt(m)-1n), factors=0, tokens=0;
  assert.deepEqual(proof.exponent_charge,[num.toString(),den.toString()]);
  for (const {q,k,j,mask} of proof.price_rows) {
    assert(prime(q) && q>=proof.target && k>=1 && j>=0 && j<=state.c);
    assert(mask>=0 && mask<(1<<state.X.length) && (mask!==0||j!==0));
    assert.equal(factors&mask,0);
    factors |= mask;
    tokens += j;
    const subset = state.X.reduce((v,f,i)=>mask&(1<<i)?v*BigInt(f):v,1n);
    assert.equal((subset*3n**BigInt(j)<<BigInt(k))-1n,BigInt(q));
    const qminus=BigInt(q-1);
    num=num*qminus+2n*den;
    den*=qminus;
  }
  assert(tokens<=state.c);
  assert.deepEqual(proof.total,[num.toString(),den.toString()]);
  assert.deepEqual(proof.residual,[residual.toString(),B.toString()]);
  assert.equal(proof.cross_product,(num*B-den*residual).toString());
  assert(num*B>=den*residual);
}

const dir=path.resolve(process.argv[2]);
for (const [name,blob] of Object.entries(record.input_blobs)) {
  const data=fs.readFileSync(path.join(dir,name));
  const hash=crypto.createHash("sha1").update("blob "+data.length+"\0").update(data).digest("hex");
  assert.equal(hash,blob);
}
const {Reader}=require(path.join(dir,"47-replay.cjs"));
const {check}=require(path.join(dir,"high47.cjs"));
const packet=JSON.parse(fs.readFileSync(path.join(dir,"47-policy.json"),"utf8"));
for (const entry of record.row_certificates) {
  if (entry.before) {
    const reader=new Reader(packet,entry.before);
    assert.deepEqual(reader.step(entry.state,entry.prior),entry.row);
    assert.deepEqual(reader.position(),entry.after);
  }
  assert(check(entry.state,entry.row));
  lowerBound(entry.state,entry.row.z,entry.lower);
}
console.log(JSON.stringify({verified:record.row_certificates.length,
  optimal:record.row_certificates.map(entry=>[entry.state.b,entry.row.z,entry.row.children.length])}));
