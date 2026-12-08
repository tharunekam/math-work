"use strict";
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");

function liftedExponent(C, cases) {
  const factors = new Map();
  for (const row of cases.filter(x => x.kind === "descendant")) {
    const j = BigInt(row.j), d = BigInt(row.d);
    for (let a=1n; a<=59n; a+=2n) {
      const left=(j*d)**a, right=(d+1n)**a;
      factors.set(left+"/"+right, left*C+right);
    }
  }
  let ratio=1n;
  for (const z of factors.values()) ratio *= z;
  return {ratio,count:factors.size};
}

function gcd(a,b) {
  while (b) [a,b]=[b,a%b];
  return a<0n?-a:a;
}

function lucasPair(t,e,n) {
  let first=2n,second=t;
  for (const bit of e.toString(2)) {
    const mixed=(first*second-t)%n;
    if (bit==="0") [first,second]=[(first*first-2n)%n,mixed];
    else [first,second]=[mixed,(second*second-2n)%n];
  }
  return (first+n)%n;
}

function quadraticTrace(t,e,n) {
  let a=0n,b=1n;
  for (const bit of e.toString(2)) {
    const aa=a*a%n, ab=a*b%n, bb=b*b%n;
    const c=(t*aa+2n*ab)%n,d=(bb-aa)%n;
    if (bit==="1") [a,b]=[(t*c+d)%n,-c];
    else [a,b]=[c,d];
  }
  return ((t*a+2n*b)%n+n)%n;
}

function check(base,C,ratio) {
  const q=BigInt(base.residue);
  const first=lucasPair(q,ratio,C),second=quadraticTrace(q,ratio,C);
  if(first!==second) throw Error("Lucas recurrence disagreement at "+base.d);
  return {d:base.d,requiredLegendre:base.requiredLegendre,originalTrace:base.trace,
    oldResidue:base.residue,oldExponentBits:656638,outerExponentBits:ratio.toString(2).length,
    exponentBits:1137390,residue:String(first),gcd:String(gcd(first-2n,C))};
}

module.exports={liftedExponent,check};
if(require.main===module) {
  const read = p => JSON.parse(fs.readFileSync(path.join(__dirname,p),"utf8"));
  const source = read("../../fixed-primary-overlap/complete.json").finalPairOptions;
  const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
  const {ratio,count}=liftedExponent(C,source);
  assert.equal(count,150);assert.equal(ratio.toString(2).length,480753);
  const oldPool=read("../../rank-six-34-directed/extended-geometry.json").pool;
  const pool=read("../short-geometry.json").pool;
  const lower=require("../symbolic/replay-complete.cjs").liftContext(oldPool,pool);
  assert.equal((lower.full*ratio).toString(2).length,1137390);
  const args=process.argv.slice(2);
  const available=fs.readdirSync(path.join(__dirname,"../symbolic")).map(f=>f.match(/^character-(\d+)\.json$/))
    .filter(Boolean).map(m=>Number(m[1])).sort((a,b)=>a-b);
  const selected=args.length?args.map(Number):available;
  for(const d of selected) {
    assert.ok(available.includes(d));
    const result=check(read("../symbolic/character-"+d+".json"),C,ratio);
    console.log(JSON.stringify(result));
  }
}
