#!/usr/bin/env node
const fs = require("node:fs");
const crypto = require("node:crypto");
const replay = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
const positions = [...replay.mixed.querySample, ...replay.outer_classifications.querySample];
const digest = crypto.createHash("sha256").update(positions.join("\n") + "\n").digest("hex");
if (digest !== "6ceb17b2ee8c98f5e2bc1ff4b6d12bde002016787d8d0c57019b97c9e3130594")
  throw Error("Different ordered sample");
const queries = positions.map(BigInt);
const factors = [[3,5,7], [11,13], [5,7,11], [3,5,7,11], [5,7,11,13], [3,5,7,11,13]];
const masks = {}, tables = {}, words = {};
for (const primes of factors) {
  const n = primes.reduce((p,q) => p*q);
  tables[n] = Array.from({length:n}, (_,r) => primes.some(p => r%p === 0));
  let mask = 0n;
  for (let r=0; r<n; r++) if (tables[n][r]) mask |= 1n << BigInt(r);
  masks[n] = mask;
  words[n] = [];
  for (let rest=mask; rest; rest >>= 64n) words[n].push(rest & 0xffffffffffffffffn);
}
const bit = (mask,i) => Boolean((mask >> i) & 1n);
const segment = (list,i) => Boolean(((list[Number(i >> 6n)] ?? 0n) >> (i & 63n)) & 1n);
const original = q => q>13n && (q%3n===0n || q%5n===0n || q%7n===0n || q%11n===0n || q%13n===0n);
const bitCases = {
  original,
  wheel105:q => q>13n && (bit(masks[105],q%105n) || q%11n===0n || q%13n===0n),
  wheel385:q => q>13n && (q%3n===0n || bit(masks[385],q%385n) || q%13n===0n),
  wheel1155:q => q>13n && (bit(masks[1155],q%1155n) || q%13n===0n),
  wheel5005:q => q>13n && (q%3n===0n || bit(masks[5005],q%5005n)),
  wheel15015:q => q>13n && bit(masks[15015],q%15015n),
  paired:q => q>13n && (bit(masks[105],q%105n) || bit(masks[143],q%143n)),
  seg1155:q => q>13n && (segment(words[1155],q%1155n) || q%13n===0n),
  seg5005:q => q>13n && (q%3n===0n || segment(words[5005],q%5005n)),
  seg15015:q => q>13n && segment(words[15015],q%15015n),
};
const arrayCases = {
  original,
  table105:q => q>13n && (tables[105][Number(q%105n)] || q%11n===0n || q%13n===0n),
  table385:q => q>13n && (q%3n===0n || tables[385][Number(q%385n)] || q%13n===0n),
  table1155:q => q>13n && (tables[1155][Number(q%1155n)] || q%13n===0n),
  table5005:q => q>13n && (q%3n===0n || tables[5005][Number(q%5005n)]),
  table15015:q => q>13n && tables[15015][Number(q%15015n)],
  table143_after_3_5_7:q => q>13n && (q%3n===0n || q%5n===0n || q%7n===0n || tables[143][Number(q%143n)]),
};

function measure(cases) {
  const keys = Object.keys(cases);
  const truth = queries.map(original);
  const expected = truth.filter(Boolean).length * 28;
  const times = Object.fromEntries(keys.map(name => [name, []]));
  for (const [name, classify] of Object.entries(cases)) {
    if (queries.some((q,i) => classify(q) !== truth[i])) throw Error("Wrong gate " + name);
  }
  for (let round=0; round<8; round++) {
    for (let i=0; i<keys.length; i++) {
      const name = keys[(i+3*round)%keys.length], classify = cases[name];
      const start = Date.now();
      let count = 0;
      for (let pass=0; pass<28; pass++) for (const q of queries) if (classify(q)) count++;
      const elapsed = Date.now()-start;
      if (count !== expected) throw Error("Changed count");
      times[name].push(elapsed);
    }
  }
  return times;
}
console.log(JSON.stringify({runtime:process.version,samples:queries.length,bit:measure(bitCases),array:measure(arrayCases)},null,2));
