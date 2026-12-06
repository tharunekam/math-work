function checkCutoff() {
  function inputs(n) {
    const result = [];
    for (let mask = 1; mask < 3 ** (n + 1); mask++) {
      let word = mask;
      const v = [];
      for (let j = 0; j <= n; j++) {
        v.push(word % 3);
        word = Math.floor(word / 3);
      }
      const prefix = [0];
      for (const coord of v) prefix.push(prefix.at(-1) + coord);
      result.push({v, prefix, first: v.findIndex(x => x > 0)});
    }
    return result;
  }
  let checked = 0, admissible = 0, obstructed = 0, tied = 0;
  for (let n = 0; n <= 4; n++) for (let m = 0; m <= 4; m++) {
    const left = inputs(n), right = inputs(m);
    for (const x of left) for (const y of right) for (let k = 0; k <= n+m; k++) {
      let threshold = -1, winners = 0, topA = -1, topB = -1;
      for (let a = 0; a <= n; a++) for (let b = 0; b <= m && a+b <= k; b++) {
        const score = Math.min(x.prefix[a+1], y.prefix[b+1]);
        if (score > threshold) {threshold = score; winners = 1; topA = a; topB = b;}
        else if (score === threshold) winners++;
      }
      if ((threshold > 0) !== (x.first + y.first <= k)) throw Error("threshold criterion");
      const rx = x.v.map((w,i) => w*Math.max(0, threshold-x.prefix[i]));
      const ry = y.v.map((w,j) => w*Math.max(0, threshold-y.prefix[j]));
      if (rx.slice(topA+1).some(Boolean) || ry.slice(topB+1).some(Boolean)) throw Error("face bound");
      if (threshold > 0 && (!rx.some(Boolean) || !ry.some(Boolean))) throw Error("zero endpoint");
      checked++;
      if (threshold > 0) admissible++; else obstructed++;
      if (winners > 1) tied++;
    }
  }
  return {checked, admissible, obstructed, tied};
}
console.log(JSON.stringify(checkCutoff()));
