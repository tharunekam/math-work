// Verify each orientation directly on all increasing tuples of fifteen labels.
import assert from 'node:assert/strict';
const labelCount = 15;
const examples = {
  "35": "00100000001100111000001101110100111000000001100000001100000011011111110011100111011111100000111010011101110100111000000001100000011100100111011111110011100111011111100001110110111000000001100000001100000011011111110011100111011111100000000000100000000100000001101111111001110011101111110000000001110010011101111111001110011101111110000011011111111111101111011111111110000111111100111001110111111000000100001110111000000001110111100000011110000000000000000",
  "44": "00110011000100110011011111110111111100010000100011000100111111111111110000000001011111101000110011011111110111111100010000100011000100111111111111110000000001011111101001110111111100010000100011000100111111111111110000000001011111101000001000000001100000011000001111111000000000001110100000001101110011111111111111000000011101111110100011111111111111000000000001111110100111111100000000000111111010000000000000111010000001111111111111111111101000000000000"
};

function inspect(table,drop) {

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
const violations=[];
for (const [positive,negative] of [[4,4],[3,5]]) {
  for (const p of chains[1][positive]) {
    for (const q of chains[0][negative]) {
      if (p[0] === q[0] && p.at(-1) === q.at(-1)) {
        assert.equal(String(positive)+String(negative), drop);
        violations.push([p,q]);
      }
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
  return {reachable:seen.size, seedPairs:seed.size, positivePairs:goals.size, shortest,
    violation:violations[0],violationCount:violations.length};
}

return search([1,2,3]);
}


const recorded = {
  "35": {
    "reachable": 25,
    "seedPairs": 9,
    "positivePairs": 17,
    "shortest": null,
    "violation": [
      [
        0,
        7,
        10
      ],
      [
        0,
        1,
        2,
        3,
        10
      ]
    ],
    "violationCount": 68
  },
  "44": {
    "reachable": 18,
    "seedPairs": 3,
    "positivePairs": 15,
    "shortest": null,
    "violation": [
      [
        0,
        6,
        10,
        14
      ],
      [
        0,
        1,
        11,
        14
      ]
    ],
    "violationCount": 29
  }
};
for (const [drop,table] of Object.entries(examples)) {
  const actual=inspect(table,drop);
  assert.deepEqual(actual,recorded[drop]);
  assert.equal(actual.shortest,null);
  console.log(JSON.stringify({omittedSeparation:drop,...actual}));
}
