import { readFileSync } from "node:fs";
import lucas from "./inverse_period_lucas.mjs";
import core from "./inverse_period_relaxed.mjs";
import { verifyEcppChains } from "./inverse_period_new_ecpp.mjs";
import { independentOrderScan } from "./inverse_period_new_independent.mjs";
const read = file => JSON.parse(readFileSync(new URL(file, import.meta.url)));
const packet = read("./inverse-period-101-130.json");
lucas.certificates = {...read("./inverse-period-lucas-supplement.json"), ...packet.lucas};
const chains = verifyEcppChains(packet.elliptic, p => lucas.verify(p));
for (const n of Object.keys(packet.elliptic)) lucas.verified.add(n);
for (const [k, factors] of Object.entries(packet.factors)) {
  let product = 1n;
  for (const [p, e] of Object.entries(factors)) {
    if (!(Number.isInteger(e) && e > 0)) throw Error("Invalid multiplicity");
    lucas.verify(BigInt(p));
    product *= BigInt(p) ** BigInt(e);
  }
  if (product !== 10n ** BigInt(k) - 1n) throw Error("Invalid complete factorization " + k);
}
if (chains.filter(x => !x.terminal).length !== packet.summary.elliptic_steps) throw Error("ECPP size");
const argv = process.argv.slice(2);
const independent = argv.includes("--independent");
const orders = argv.filter(x => x !== "--independent").map(Number);
for (const k of (orders.length ? orders : packet.summary.processed_orders)) {
  const expected = packet.scans[k];
  if (!expected || !expected.complete) throw Error("No finished order " + k);
  const row = independent ? independentOrderScan(k, packet.factors[k]) :
    core.search(k, packet.factors[k], null, Infinity);
  const matches = row.relaxed_matches || row.relaxed_encodings;
  if (expected.exact_denominators !== row.exact_denominators ||
      expected.width_candidates !== row.width_candidates || matches.length) throw Error("Search differs at " + k);
  console.log(JSON.stringify({k, denominators:row.exact_denominators, widths:row.width_candidates, matches:matches.length}));
}
