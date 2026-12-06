import {readFileSync} from "node:fs";
import {historyStripeCharges, makeStripeFeasibility} from "./partial_stripe_feasibility.mjs";

function bruteHistory(trace, line, offset) {
  const odd = trace.filter(([, , width]) => width % 2);
  let charges = 0n;
  for (let mask = 0; mask < 2 ** odd.length; mask++) {
    let charge = 0;
    const counts = new Int16Array(line + 1);
    for (let i = 0; i < odd.length; i++) {
      const [, y, , h] = odd[i];
      const sign = mask & (2 ** i) ? 1 : -1;
      charge += sign * h / 2;
      for (let z = y; z < Math.min(line + 1, y + h); z++) counts[z] += sign;
    }
    if (counts.every(n => n === 0)) charges |= 1n << (offset + BigInt(charge));
  }
  return charges;
}

function runTests(boards) {
  let seed = 6160027;
  function random(n) {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    return Math.floor((seed / 4294967296) * n);
  }
  let randomCases = 0, nonempty = 0, randomNonzeroCharge = 0;
  for (let q = 0; q < 3000; q++) {
    const line = random(7), trace = [];
    const count = 1 + random(9);
    for (let i = 0; i < count; i++) {
      const h = 2 + 2 * random(4), w = h + (random(2) ? -1 : 1);
      trace.push([Math.min(h, w), random(line + 1), w, h]);
    }
    const offset = BigInt(trace.reduce((sum, row) => sum + row[3] / 2, 0));
    const expected = bruteHistory(trace, line, offset);
    const actual = historyStripeCharges(trace, line, offset, 16);
    if (expected !== actual) throw Error("Independent history-flow mismatch");
    if (expected) nonempty++;
    if (expected & ~(1n << offset)) randomNonzeroCharge++;
    randomCases++;
  }
  let cuts = 0, geometricNonzeroCharges = 0;
  for (const {tiles} of boards) for (const transpose of [false, true]) {
    const projected = tiles.map(([k, x, y, w, h]) => transpose ? [k,y,x,h,w] : [k,x,y,w,h]);
    const labels = projected.map(r => r[0]), offset = BigInt(labels.reduce((a,k) => a + (k+k%2)/2, 0));
    const feasible = makeStripeFeasibility(labels, true, 6);
    for (const line of new Set(projected.map(t => t[2]))) {
      const trace = [];
      let fixedX = 0, fixedY = 0, remaining = 0, actualCharge = 0;
      for (let i = 0; i < projected.length; i++) {
        const [k, x, y, w, h] = projected[i];
        if (y > line) { remaining |= 2 ** i; continue; }
        trace.push([k, y, w, h]);
        if (w % 2) {
          fixedX |= 2 ** i;
          actualCharge += (x % 2 ? -1 : 1) * h / 2;
        } else fixedY += (y % 2 ? -1 : 1) * w / 2;
      }
      const flow = historyStripeCharges(trace, line, offset, 16);
      if (!(flow & (1n << (offset + BigInt(actualCharge))))) throw Error("Lost genuine geometric charge");
      if (!feasible(remaining, fixedX, fixedY, line, trace)) throw Error("Rejected genuine complete layout");
      if (actualCharge) geometricNonzeroCharges++;
      cuts++;
    }
  }
  return {randomCases, nonempty, randomNonzeroCharge, boards: boards.length, cuts, geometricNonzeroCharges};
}
const boards = [7,8,9,10].flatMap(n => JSON.parse(readFileSync(
  new URL(`raw-oblong-global-order-${n}.json`, import.meta.url), "utf8")).positives);
console.log(JSON.stringify(runTests(boards), null, 2));
