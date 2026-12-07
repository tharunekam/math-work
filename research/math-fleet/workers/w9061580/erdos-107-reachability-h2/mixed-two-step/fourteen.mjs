import assert from 'node:assert/strict';

const orientation = '0011000000100111110111111111011111000000100000000000000110000110011111111111100111110111111111011111000000100000000001001111011110011111111111101111101111100000010000000000000010000011001111111111110000000000000000000000010000011001111111111110000000000101111101111001111111111110010111110111101111111111111111111100111111111111000111111111111011111110000000000000';

function subsets(n, length) {
  const rows = [];
  function extend(row, next) {
    if (row.length === length) {
      rows.push(row);
      return;
    }
    for (let v=next; v<=n-length+row.length; v++) extend([...row,v],v+1);
  }
  extend([],0);
  return rows;
}

function geometry(n) {
  const pairs = subsets(n,2);
  const triples = subsets(n,3);
  const pairNumber = new Map(pairs.map((p,i)=>[p.join(','),i]));
  const tripleNumber = new Map(triples.map((p,i)=>[p.join(','),i]));
  const chain = Array.from({length:7}, (_,k)=>k<2 ? [] : subsets(n,k).map(word=>({
    word,
    start:word[0],
    end:word.at(-1),
    pair:pairNumber.get(word.slice(-2).join(',')),
    turns:word.slice(2).map((_,i)=>tripleNumber.get(word.slice(i,i+3).join(','))),
  })));
  const packets = chain[4].map(({word})=>[3,2,1,0].map(drop=>
    tripleNumber.get(word.filter((_,j)=>j!==drop).join(','))));
  const centre = [[6,7,8],[6,7,9],[6,8,9],[7,8,9]].map(p=>tripleNumber.get(p.join(',')));
  return {n,pairs,triples,pairNumber,tripleNumber,chain,packets,centre};
}

function checkLaws(g,bits) {
  assert.equal(bits.length,g.triples.length);
  assert.deepEqual(g.centre.map(i=>bits[i]),[1,1,0,0]);
  for (const [a,b,c,d] of g.packets) {
    assert.ok(Number(bits[a]!==bits[b])+Number(bits[b]!==bits[c])+Number(bits[c]!==bits[d])<=1);
  }
  const chains = [0,1].map(sign=>g.chain.map(rows=>rows.filter(r=>r.turns.every(i=>bits[i]===sign))));
  assert.equal(chains[1][5].length,0);
  assert.equal(chains[0][6].length,0);
  assert.ok(chains[0][5].length>0);
  for (const [p,q] of [[4,4],[3,5]]) {
    const endpoints = new Set(chains[1][p].map(r=>g.n*r.start+r.end));
    assert.ok(chains[0][q].every(r=>!endpoints.has(g.n*r.start+r.end)));
  }
  return chains;
}

const old = geometry(14), next = geometry(15);
const bits = Array.from(orientation,Number);
const chains = checkLaws(old,bits);
const forward = old.pairs.map(()=>new Set()), reverse = old.pairs.map(()=>new Set());
function arc(u,v) {
  forward[u].add(v);
  reverse[v].add(u);
}
for (const [i,[a,b,c]] of old.triples.entries()) {
  let sequence = [[b,c],[a,c],[a,b]].map(p=>old.pairNumber.get(p.join(',')));
  if (!bits[i]) sequence.reverse();
  arc(sequence[0],sequence[1]); arc(sequence[1],sequence[2]);
}
for (const [p,q] of [[3,3],[2,4]]) {
  for (const pos of chains[1][p]) for (const neg of chains[0][q]) {
    if (pos.start===neg.start) arc(pos.pair,neg.pair);
  }
}
function close(initial,graph) {
  const result = new Set(initial);
  for (const p of result) for (const q of graph[p]) result.add(q);
  return result;
}
const seeds = new Set(chains[0][5].map(r=>r.pair));
const goals = new Set(chains[1][4].map(r=>r.pair));
const above = close(seeds,forward), below = close(goals,reverse);
assert.ok([...above].every(p=>!below.has(p)));
const free = old.pairs.map((_,i)=>i).filter(i=>!above.has(i)&&!below.has(i));
const projection = next.triples.map(t=>t[2]===14
  ? -1-old.pairNumber.get(t.slice(0,2).join(','))
  : old.tripleNumber.get(t.join(',')));
let extensions = 0;
function extend(yes,no) {
  if ([...yes].some(p=>no.has(p))) return;
  const choice = free.find(p=>!yes.has(p)&&!no.has(p));
  if (choice===undefined) {
    const full = projection.map(i=>i>=0 ? bits[i] : Number(yes.has(-1-i)));
    checkLaws(next,full);
    extensions++;
    return;
  }
  extend(close([...yes,choice],forward),no);
  extend(yes,close([...no,choice],reverse));
}
extend(above,below);
const result = {negativeTerminalPairs:seeds.size,positiveTerminalPairs:goals.size,
  forcedPositive:above.size,forcedNegative:below.size,free:free.length,extensions};
assert.deepEqual(result,{negativeTerminalPairs:6,positiveTerminalPairs:17,
  forcedPositive:16,forcedNegative:20,free:55,extensions:744});
console.log(JSON.stringify(result));
