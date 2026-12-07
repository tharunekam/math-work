import {readFileSync} from "node:fs";

function auditBarkerTerms(source, maxK = 100000) {
  const terms = source.split(/\r?\n/).filter(line => /^%[STU] A117547 /.test(line))
    .flatMap(line => line.slice(11).split(",").filter(Boolean).map(BigInt));
  const offset = source.match(/^%O A117547 (\d+),/m);
  if (!offset || Number(offset[1]) !== 1 || terms.length < 6) throw Error("Unexpected entry format");
  const a = [0n, ...terms], numerator = [0n,0n,2n,-1n,-52n,9n];
  for (let n = 0; n < a.length; n++) {
    const coefficient = a[n] - 6n*(a[n-1] ?? 0n) + (a[n-2] ?? 0n);
    if (coefficient !== (numerator[n] ?? 0n)) throw Error("Numerator coefficient at index " + n);
  }
  const limit = 2n*BigInt(maxK)**2n + 1n, powers = new Set([1n]);
  for (let base = 2n; base*base <= limit; base++)
    for (let p = base*base; p <= limit; p *= base) powers.add(p);
  const direct = [];
  for (let k=0; k<=maxK; k++) if (powers.has(2n*BigInt(k)**2n+1n)) direct.push(k);
  const expected = terms.filter(k => k<=BigInt(maxK)).map(Number);
  if (String(direct)!==String(expected)) throw Error("Finite sequence disagrees with source");
  return {termCount:terms.length,recurrenceIndices:[6,terms.length],seriesIndices:[0,terms.length],directRange:[0,maxK],direct};
}

if (process.argv.length !== 3) throw Error("Pass the path to the pinned A117547.seq file listed in source-fidelity.json");
console.log(JSON.stringify(auditBarkerTerms(readFileSync(process.argv[2], "utf8")), null, 2));
