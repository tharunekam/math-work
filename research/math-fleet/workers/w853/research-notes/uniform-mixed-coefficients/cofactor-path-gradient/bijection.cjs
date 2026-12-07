'use strict';

function checkBijections(n) {
  let pairs = 0;
  let reversedEdgeCases = 0;
  for (let i = 0; i < n; i++) for (let v = 0; v + 1 < n; v++) {
    const w = v + 1;
    if (i === v || i === w) continue;
    const matching = Array(n).fill(-1);
    function move(source, v, w) {
      const next = source.slice();
      const u = source.indexOf(w);
      if (u === v) {
        next[v] = source[w];
        next[w] = v;
      } else next[u] = v;
      return next;
    }
    function visit(row, used) {
      if (row === n) {
        const target = move(matching, v, w);
        if (target.includes(w) || new Set(target).size !== n ||
            target.some((j,r) => j === r) ||
            move(target, w, v).some((j,r) => j !== matching[r])) throw Error('bijection');
        const diff = Array(n).fill(0);
        for (let r = 0; r < n; r++) if (r !== i) {
          diff[Math.abs(r - matching[r])]--;
          diff[Math.abs(r - target[r])]++;
        }
        const a = diff.indexOf(1), b = diff.indexOf(-1);
        if (a < 1 || b < 1 || Math.abs(a-b) !== 1 || diff.reduce((s,v) => s+Math.abs(v),0) !== 2)
          throw Error('edge lengths');
        pairs++;
        if (matching[v] === w) reversedEdgeCases++;
        return;
      }
      if (row === i) { visit(row + 1, used); return; }
      for (let j = 0; j < n; j++) if (j !== row && !(used & (1 << j))) {
        matching[row] = j;
        visit(row + 1, used | (1 << j));
      }
    }
    visit(0, 1 << v);
  }
  return {n,pairs,reversedEdgeCases};
}
function run() {return [3,4,5,6,7,8].map(checkBijections);}
if (require.main === module) console.log(JSON.stringify(run(),null,2));
module.exports = {checkBijections,run};
