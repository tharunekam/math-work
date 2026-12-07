// The turn table is in increasing lexicographic triple order, with zero-based labels.
import assert from 'node:assert/strict';

const labelCount = 15;
const examples = ['10000011000000000010000001011111110100011000001111111010111000111100010000000000000010010110000010000001011111110101011111011111111010111010111111010000000000000011010111011111110101011111011111111010111010111111010000001000100011010110001100000111111101011100011110001000000000000001001011111111101011100011111101000000000000001001011011100011110001000000000000001001011111110100000000000000010101100000000000000000101110001000110101100011010111010110111', '10101010100000001010100001110101110001010100001010100000000000010111000000001110000000000000001010100001110101111101010100001010100000000000010111110000001111100001110011110101111111010100011010100010000000010111110000001111100001110110101000000101000000000000001011111000000111110000000000101010001000000001011111000000111110000111111000000001011111000000111110000111111111111101000111111000111111100000011111000000000011111000111111100000000001111110011'];

function inspect(table) {

function subsets(size) {
  const result = [];
  function visit(prefix, next) {
    if (prefix.length === size) {
      result.push(prefix);
      return;
    }
    for (let x = next; x <= labelCount - size + prefix.length; x++) {
      visit([...prefix, x], x + 1);
    }
  }
  visit([], 0);
  return result;
}

const pairs = subsets(2);
const triples = subsets(3);
const number = tuples => new Map(tuples.map((v, i) => [v.join(','), i]));
const pairIndex = number(pairs);
const tripleIndex = number(triples);
const pair = (a, b) => pairIndex.get([a,b].join(','));
const turn = (a, b, c) => Number(table[tripleIndex.get([a,b,c].join(','))]);
const terminal = word => pair(...word.slice(-2));

assert.equal(table.length, triples.length);
assert.ok(/^[01]+$/.test(table));
assert.deepEqual([turn(6,7,8), turn(6,7,9), turn(6,8,9), turn(7,8,9)], [1,1,0,0]);
for (const [a,b,c,d] of subsets(4)) {
  const packet = [turn(a,b,c), turn(a,b,d), turn(a,c,d), turn(b,c,d)];
  assert.ok(packet.slice(1).filter((bit,i) => bit !== packet[i]).length <= 1);
}

const chains = [[], []];
for (const sign of [0,1]) {
  for (let size = 2; size <= 6; size++) {
    chains[sign][size] = subsets(size).filter(word =>
      word.slice(2).every((x,i) => turn(word[i], word[i+1], x) === sign));
  }
}
assert.equal(chains[1][5].length, 0);
assert.equal(chains[0][6].length, 0);
assert.ok(chains[0][5].length > 0);
for (const [positive,negative] of [[4,4],[3,5]]) {
  for (const p of chains[1][positive]) {
    for (const q of chains[0][negative]) {
      assert.ok(p[0] !== q[0] || p.at(-1) !== q.at(-1));
    }
  }
}

function search(families) {
  const edges = Array.from({length:pairs.length}, () => []);
  function edge(from, to, kind, witness) {
    if (families.includes(kind)) edges[from].push({from,to,kind,witness});
  }
  for (const [a,b,c] of triples) {
    const ordered = [pair(b,c),pair(a,c),pair(a,b)];
    if (!turn(a,b,c)) ordered.reverse();
    edge(ordered[0], ordered[1], 1, [a,b,c]);
    edge(ordered[1], ordered[2], 1, [a,b,c]);
  }
  for (const [positive,negative,kind] of [[3,3,2],[2,4,3]]) {
    for (const p of chains[1][positive]) {
      for (const q of chains[0][negative]) {
        if (p[0] === q[0]) edge(terminal(p), terminal(q), kind, [p,q]);
      }
    }
  }
  const seed = new Map(chains[0][5].map(word => [terminal(word),word]));
  const goals = new Map(chains[1][4].map(word => [terminal(word),word]));
  const queue = [...seed.keys()];
  const seen = new Set(queue);
  const back = new Map();
  for (let head = 0; head < queue.length; head++) {
    for (const arc of edges[queue[head]]) {
      if (seen.has(arc.to)) continue;
      seen.add(arc.to);
      queue.push(arc.to);
      back.set(arc.to, arc);
    }
  }
  const end = queue.find(v => goals.has(v));
  let shortest = null;
  if (end !== undefined) {
    let v = end;
    const path = [];
    while (back.has(v)) {
      const arc = back.get(v);
      path.unshift({from:pairs[arc.from], to:pairs[arc.to], kind:arc.kind, witness:arc.witness});
      v = arc.from;
    }
    shortest = {length:path.length, seed:seed.get(v), path, end:goals.get(end)};
  }
  return {reachable:seen.size, seedPairs:seed.size, positivePairs:goals.size, shortest};
}

const results = {};
for (const families of [[1,2,3],[2,3],[1,3],[1,2]]) {
  results[families.join('')] = search(families);
}
return results;
}

const first = inspect(examples[0]), second = inspect(examples[1]);
for (const results of [first,second]) {
  assert.equal(results['123'].shortest.length, 2);
  assert.equal(results['23'].shortest.length, 2);
}
assert.equal(first['13'].shortest, null);
assert.equal(first['12'].shortest, null);
console.log(JSON.stringify({first,second},null,2));
