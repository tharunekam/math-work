// Exhaustively test every three-witness system on at most six labelled sites.
// A value of zero means the site is not a reconstruction target.
const reports = [];
for (let n = 1; n <= 6; ++n) {
  const full = (1 << n) - 1;
  const bits = Array.from({length: full + 1}, (_,m) => m.toString(2).replaceAll('0', '').length);
  const choices = Array.from({length:n}, (_, x) => [
    0, ...bits.flatMap((s, mask) => s === 3 && !(mask & (1 << x)) ? [mask] : [])
  ]);
  const w = Array(n).fill(0);
  let systems = 0, totalRemoved = 0, maxRemoved = 0;
  function test(target) {
    let pending = target, removed = 0;
    const order = [];
    while (pending) {
      const bit = pending & -pending;
      const x = 31 - Math.clz32(bit);
      order.push(x);
      removed |= bit;
      pending &= ~(bit | w[x]);
    }
    if (4*order.length < bits[target]) throw Error('quarter bound');
    let known = full & ~removed;
    for (const x of order) {
      if ((known & w[x]) !== w[x] || bits[w[x]] !== 3) throw Error('invalid witnesses');
      known |= 1 << x;
    }
    if (known !== full) throw Error('incomplete reconstruction');
    systems++;
    totalRemoved += order.length;
    maxRemoved = Math.max(maxRemoved, order.length);
  }
  function enumerate(x, target) {
    if (x === n) { test(target); return; }
    for (const mask of choices[x]) {
      w[x] = mask;
      enumerate(x+1, mask ? target | (1 << x) : target);
    }
  }
  enumerate(0,0);
  reports.push({n,systems,totalRemoved,maxRemoved});
}
const result = {reports,systems:reports.reduce((s,r)=>s+r.systems,0),failures:0};
console.log(JSON.stringify(result,null,2));
