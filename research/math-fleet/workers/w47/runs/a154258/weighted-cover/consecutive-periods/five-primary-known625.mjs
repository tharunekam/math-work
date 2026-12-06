function conditionalPeaks({p: decimal, D}) {
  const p = BigInt(decimal);
  const fib = [0n, 1n];
  for (let k = 2; k <= D + 1; k++) fib.push((fib[k-2] + fib[k-1]) % p);
  const returns = k => fib[k] === 0n && fib[k+1] === 1n;
  if (!returns(D) || [2,3,5].some(q => D % q === 0 && returns(D/q))) throw Error("wrong period " + p);
  function orbits(square) {
    const ids = [], tables = [], keys = new Map();
    for (let a = 0; a < 30; a++) {
      const freq = new Map();
      for (let i = 0; i < 125; i++) {
        let x = fib[(2*a + 60*i) % D];
        if (square) x = x*x % p;
        freq.set(x, 1 + (freq.get(x) || 0));
      }
      const pairs = [...freq].sort(([x],[y]) => x<y ? -1 : x>y ? 1 : 0);
      const key = pairs.map(([x,m]) => x+"x"+m).join(",");
      if (!keys.has(key)) { keys.set(key,tables.length); tables.push(pairs); }
      ids.push(keys.get(key));
    }
    return {ids,tables};
  }
  const ordinary = orbits(false), squares = orbits(true);
  const peaks = ordinary.tables.map(xs => squares.tables.map(ys => {
    const count = new Map();
    let best = 0;
    for (const [x,m] of xs) for (const [y,k] of ys) {
      let z = x+y;
      if (z >= p) z -= p;
      const t = (count.get(z) || 0) + m*k;
      count.set(z,t);
      if (t>best) best=t;
    }
    return best;
  }));
  return {p:decimal,D,ordinary:ordinary.ids,squares:squares.ids,peaks,maximum:Math.max(...peaks.flat())};
}

import { readFileSync } from "node:fs";
const previous = JSON.parse(readFileSync(new URL("./two-exceptions-five.json", import.meta.url), "utf8"));
const fields = previous.prefixes.filter(row => row.Q === 625);
if (fields.length !== 15) throw Error("missing order-625 prefix");
const rows = fields.map(conditionalPeaks);
const histogram = {};
for (let a = 0; a < 30; a++) for (let b = 0; b < 30; b++) {
  const sum = rows.reduce((v,row) => v+row.peaks[row.ordinary[a]][row.squares[b]],0);
  histogram[sum]=(histogram[sum]||0)+1;
}
console.log(JSON.stringify({sitesPerCell:15625,rows,histogram},null,2));
