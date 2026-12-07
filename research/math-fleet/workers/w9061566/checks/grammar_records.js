"use strict";

function verify(n, maxMarks) {
  const intervals = [];
  for (let left = 0; left < n; left++) {
    for (let right = left + 1; right <= n; right++) {
      if (left !== 0 || right !== n) intervals.push([left, right]);
    }
  }
  const counts = Array(maxMarks + 1).fill(0);
  function visit(family, first) {
    const events = family.flatMap(([a, b]) => [[a, 1, -b], [b, 0, -a]])
      .sort((x, y) => x[0]-y[0] || x[1]-y[1] || x[2]-y[2]);
    const stack = [], recovered = [];
    for (const [pos, open] of events) {
      if (open) stack.push(pos);
      else recovered.push([stack.pop(), pos]);
    }
    const serial = xs => JSON.stringify(xs.slice().sort((x,y) => x[0]-y[0] || x[1]-y[1]));
    if (stack.length || serial(recovered) !== serial(family)) throw Error("failed to reconstruct");
    counts[family.length]++;
    if (family.length === maxMarks) return;
    for (let i=first; i<intervals.length; i++) {
      const [a, b] = intervals[i];
      if (family.some(([c, d]) => (a<c && c<b && b<d) || (c<a && a<d && d<b))) continue;
      visit([...family, intervals[i]], i+1);
    }
  }
  visit([], 0);
  return counts;
}

for (let n = 1; n <= 8; n++) console.log(JSON.stringify({positions:n, levels:verify(n, 4)}));
