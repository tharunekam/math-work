"use strict";

// Exact audit of the replacement rows in SeamTail.md.
const fs = require("node:fs");
const path = require("node:path");

function verifySeamTail(base) {
  const Q = 27511871n;
  const m = 100117n;
  const radius = (m - 3n) / 2n;
  const H = 3021420525731517924n;
  const intervals = [[20417108,20417516],[20416290,20417107],[20414654,20416289],
    [20411383,20414653],[10180346,10186886],[5064828,5077908],[2507069,2533229],
    [1228190,1280511],[588751,688865],[0,209286],[269032,369146]];
  const check = (test, message) => { if (!test) throw new Error(message); };
  check(base.marks === 27522116 && base.prefix_max_diameter < Number(Q), "earlier certificate");
  const retained = base.terminal_rows.filter(([j]) => j < 51);
  const singletons = base.terminal_rows.filter(([j]) => j >= 51);
  check(singletons.length === intervals.length && singletons.every(row => row[3] === 1), "original tail");
  const cuts = [BigInt(retained[0][1]), ...retained.map(row => BigInt(row[2]))];
  check(cuts[0] === 0n && cuts[cuts.length-1] === Q-1n, "ruler endpoints");
  check(retained.every((row,i) => BigInt(row[1]) === cuts[i]), "consecutive old chunks");
  const sorted = intervals.slice().sort((a,b) => a[0]-b[0]);
  check(sorted.every(([a,b],i) => 0 <= a && a <= b && BigInt(b) < Q &&
    (i === 0 || a > sorted[i-1][1])), "disjoint parameter intervals");
  const height = x => 2n*Q*m*x + ((m*x*x) % Q);
  let count = base.marks - singletons.length;
  let pairs = BigInt(base.within_row_pairs);
  let lastMark = 0n, checks = 0;
  const rows = [];
  for (let i = 0; i < intervals.length; i++) {
    const j = 51+i, start = 1n << BigInt(j);
    const end = j === 61 ? H : 2n*start-1n;
    const [a,b] = intervals[i];
    const origin = height(BigInt(a));
    let cutIndex = 0;
    for (let n = a; n <= b; n++) {
      const x = BigInt(n);
      while (cutIndex < cuts.length && cuts[cutIndex] < x-radius) cutIndex++;
      check(cutIndex < cuts.length && cuts[cutIndex] <= x+radius, "missing separating boundary");
      const mark = start + height(x)-origin;
      check(mark > lastMark && mark <= end, "coordinate outside its row");
      if (n > a) {
        check(mark-1n <= (BigInt(j+1)*BigInt(count)) ** 2n, "pre-mark density");
        checks++;
      }
      count++;
      lastMark = mark;
    }
    const s = b-a+1;
    rows.push([j,a,b,s]);
    pairs += BigInt(s)*BigInt(s-1)/2n;
    check(end <= (BigInt(j+1)*BigInt(count)) ** 2n, "row end density");
    checks++;
  }
  check(H === (62n*BigInt(count))**2n && H+1n < (1n<<62n), "exact first failure");
  return {horizon:H.toString(),first_failure:(H+1n).toString(),marks:count,
    unique_within_row_pairs:pairs.toString(),largest_coordinate:lastMark.toString(),tail_cutoffs_checked:checks,tail_rows:rows};
}

const seed = JSON.parse(fs.readFileSync(path.join(__dirname,"RulerEpochReceipt.json"),"utf8"));
console.log(JSON.stringify(verifySeamTail(seed),null,2));
