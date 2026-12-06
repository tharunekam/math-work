"use strict";
const fs = require("node:fs");
const path = require("node:path");

function parentCheck({worker, forest, math, check, arithmetic, priceAt, coverPrices, hints, cap}) {
  const read = p => JSON.parse(fs.readFileSync(p, "utf8"));
  const sup = read(path.join(__dirname, "outer-certificate.json"));
  const {verifyPrimeArchive} = require(path.join(forest, "verify-primes.cjs"));
  const {verifyForcedTree} = require(path.join(forest, "verify.cjs"));
  const {makeAdaptiveChecker} = require(path.join(worker, "zero/frontier/render_adaptive.cjs"));
  const archive = verifyPrimeArchive(hints.concat(sup.newLucas));
  const seed = {...sup.seed, b: BigInt(sup.seed.b), D: BigInt(sup.seed.D), X: sup.seed.X.map(BigInt)};
  const lower = verifyForcedTree(cap, archive.prime, seed);
  lower.consume(sup.root43certificate);

  const numeric = x => BigInt(x) <= 9007199254740991n ? Number(x) : String(x);
  const compare = (a,b) => BigInt(a)<BigInt(b) ? -1 : BigInt(a)>BigInt(b) ? 1 : 0;
  const normalize = s => ({level:s.level ?? s.l, b:numeric(s.b), c:s.c ?? 0,
    D:String(s.D), X:s.X.map(numeric).sort(compare)});
  const key = s => [s.level,s.b,s.c,s.D,...s.X].join("/");
  const upper = new Map();
  const add = (s,w) => {
    if (upper.has(key(s))) throw Error("Repeated outer witness " + key(s));
    upper.set(key(s), w);
  };
  const donor = read(path.join(worker, "positive/fallback/direct-rows/prime61-positive-constraints.json")).rows;
  const named = new Map(donor.map(r => [r.id, normalize(r)]));
  const adaptive = makeAdaptiveChecker(arithmetic, priceAt, coverPrices);
  for (const v of donor) {
    if (!v.zero) {
      add(named.get(v.id), {...v.witness, children: v.edges.map(i=>named.get(i)).sort((a,b)=>compare(a.b,b.b))});
      continue;
    }
    const tree = adaptive.prove({level:v.l,b:String(v.b),D:v.D,X:v.X.map(String)}, 5000);
    if (!tree.ok) throw Error("Unresolved outer certificate at " + v.id);
    for (const row of tree.rows) {
      const s = normalize(row.s);
      if (row.terminal) { add(s,{terminal:true,children:[]}); continue }
      const p = row.p, prices = new Map(row.s.X.map((x,i)=>[String(x),p.a[i]])), den=BigInt(p.H)-1n;
      add(s,{z:p.z,H:p.H,scale:p.M,e:[7,13,17,19,31,61,89].find(k=>(1n<<BigInt(k))-1n>=BigInt(p.z)),
        rate:String((2n*BigInt(p.M)+den-1n)/den), costs:s.X.map(x=>String(prices.get(String(x)))),
        children:row.children.map(normalize).sort((a,b)=>compare(a.b,b.b))});
    }
  }
  const small = read(path.join(worker, "positive/fallback/smallest/exact-family-census.json"));
  for (const a of small.upper) add(a.state,a.witness);
  for (const a of sup.positive43Upper) add(a.s,a.w);
  const root = normalize(sup.seed), rootWitness = upper.get(key(root));
  if (!check(root,rootWitness) || JSON.stringify(rootWitness.children.map(a=>String(a.b))) !== JSON.stringify(sup.root43certificate[3]))
    throw Error("Parent witness and lower certificate disagree");
  return {
    consume47(row) { lower.consume(row) },
    finish() {
      const todo = rootWitness.children.slice(1).reverse();
      let i = 0;
      while (todo.length) {
        const s=todo.pop(),w=upper.get(key(s)),c=sup.afterPrime47[i++];
        if (!w || !check(s,w) || JSON.stringify(w.children.map(z=>String(z.b))) !== JSON.stringify(c ? c[3] : []))
          throw Error("Outer witnesses differ at " + key(s));
        lower.consume(c);
        for (let j=w.children.length-1;j>=0;j--) todo.push(w.children[j]);
      }
      if (i!==sup.afterPrime47.length || upper.size!==i+1) throw Error("Incomplete outer graph");
      const result=lower.finish();
      if (result.states!==355464 || result.distinct_products!==result.states || result.edges!==result.states-1)
        throw Error("Complete family cardinality disagreement");
      return result;
    }
  };
}
module.exports={parentCheck};
