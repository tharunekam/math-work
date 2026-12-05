"use strict";

// Enumerate actual edges on each marked induced graph. Relabeling the two
// classes transports each private color along the relabeling and fixes every
// shared color and the background, so one subset of each size suffices.
function palette(left, right, modes) {
  const colors = new Set(["background"]);
  function record(mode, slot, key) {
    if (mode === 1) colors.add(slot);
    if (mode === 2) colors.add(slot + "/" + key);
  }
  for (const i of left) {
    record(modes[1], "left-mark", i);
    for (const j of left) {
      if (i < j) record(modes[0], "left-pair", i + "," + j);
    }
  }
  for (const i of right) {
    record(modes[3], "right-mark", i);
    for (const j of right) {
      if (i < j) record(modes[2], "right-pair", i + "," + j);
    }
  }
  for (const i of left) {
    for (const j of right) record(modes[4], "cross", i + "," + j);
  }
  return colors;
}

function verify(witnesses) {
  let representedSubsets = 0n;
  let explicitSmallSubsets = 0;
  let representatives = 0;
  const subsetsByMask = (size, mask) =>
    Array.from({length: size}, (_, i) => i).filter(i => mask & (1 << i));
  for (const [c,m,a,b,...modes] of witnesses) {
    const left = Array.from({length:a}, (_, i) => i);
    const right = Array.from({length:b}, (_, i) => i);
    if (palette(left, right, modes).size !== c) throw Error("wrong total " + c);
    const table = [];
    for (let i=0; i<=a; i++) {
      table[i] = [];
      for (let j=0; j<=b; j++) {
        const count = palette(left.slice(0,i), right.slice(0,j), modes).size;
        if (count === m) throw Error("forbidden count " + [c,m,i,j]);
        table[i][j] = count;
        representatives++;
      }
    }
    representedSubsets += 1n << BigInt(a+b);
    if (a+b <= 13) {
      for (let x=0; x<(1<<a); x++) {
        const l = subsetsByMask(a,x);
        for (let y=0; y<(1<<b); y++) {
          const r = subsetsByMask(b,y);
          if (palette(l,r,modes).size !== table[l.length][r.length])
            throw Error("class permutation changed a restricted color count");
          explicitSmallSubsets++;
        }
      }
    }
  }
  return {witnesses: witnesses.length, representatives, explicitSmallSubsets,
          representedSubsets: representedSubsets.toString()};
}

if (typeof module !== "undefined" && require.main === module) {
  const fs = require("node:fs");
  const rows = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
  const witnesses = rows.map(({c,m,witness}) => [c,m,...witness]);
  console.log(JSON.stringify(verify(witnesses), null, 2));
}
