'use strict';

function circleCover(base, digits) {
  const lo = Math.ceil((Math.min(...digits) - base + 1) / (base - 1));
  const hi = Math.floor(Math.max(...digits) / (base - 1));
  const states = Array.from({length: hi - lo + 1}, (_, i) => lo + i);
  const queue = [{states, word: []}];
  const seen = new Set([states.join(',')]);
  for (let i = 0; i < queue.length; i++) {
    for (let w = 0; w < base; w++) {
      const next = new Set();
      for (const c of queue[i].states) {
        for (const z of digits) {
          const u = base * c - z + w;
          if (lo <= u && u <= hi) next.add(u);
        }
      }
      const word = queue[i].word.concat(w);
      if (!next.size) return {full: false, shortestOmittedWord: word, visited: i + 1};
      const ordered = Array.from(next).sort((a, b) => a - b);
      const key = ordered.join(',');
      if (!seen.has(key)) {
        seen.add(key);
        queue.push({states: ordered, word});
      }
    }
  }
  return {full: true, shortestOmittedWord: null, visited: queue.length};
}

function gcd(a, b) { return b === 0 ? a : gcd(b, a % b); }

function test() {
  const census = [];
  for (const [p, maxDigit] of [[2, 24], [3, 25], [5, 16], [7, 15]]) {
    let total = 0, full = 0, largestGapDepth = 0;
    function enumerate(row) {
      if (row.length === p) {
        if (row.reduce(gcd) !== 1) return;
        const completeResidues = new Set(row.map(z => z % p)).size === p;
        const result = circleCover(p, row);
        if (result.full !== completeResidues) throw Error('prime mask classification failed: ' + row);
        total++;
        if (result.full) full++;
        else largestGapDepth = Math.max(largestGapDepth, result.shortestOmittedWord.length);
        return;
      }
      const remaining = p - row.length - 1;
      for (let x = row.at(-1) + 1; x <= maxDigit - remaining; x++) enumerate(row.concat(x));
    }
    enumerate([0]);
    census.push({p, maxDigit, total, full, largestGapDepth});
  }
  const examples = [[3,[0,1]],[3,[0,1,6]],[3,[0,1,5]],[4,[0,1,8,9]],
    [4,[0,1,4,5,8]],[4,[0,1,4,5,8,9]],[6,[0,1,6,7,12,13]]]
    .map(([base,digits]) => ({base,digits,...circleCover(base,digits)}));
  return {command: 'node verify_digit_mask_automaton.js', census, examples};
}

if (require.main === module) process.stdout.write(JSON.stringify(test(), null, 2) + '\n');
module.exports = {circleCover};

