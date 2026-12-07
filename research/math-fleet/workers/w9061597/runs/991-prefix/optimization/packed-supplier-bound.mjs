// Replays the published SharpCheck recurrence for the registered 991/1531 prefix.
// Run with Node.js 18 or later. All tests on weights and states use exact integers.
const precision = 88;
const horizon = 2n ** BigInt(precision);
const scale = 2n ** BigInt(precision + 40);
const lowerNum = 6561n * horizon;
const lowerDen = 4096n * (horizon + 1n);
const forbidden = new Set([7n, 17n, 67n, 83n, 331n, 661n]);
const fermatCache = new Map();
const massCache = new Map();

const maximum = (a, b) => a > b ? a : b;
const ceilDiv = (a, b) => (a + b - 1n) / b;

function powerMod(base, exponent, modulus) {
  let result = 1n;
  for (let e = exponent; e > 0n; e >>= 1n) {
    if (e & 1n) result = result * base % modulus;
    base = base * base % modulus;
  }
  return result;
}

function admissible(prime) {
  if (fermatCache.has(prime)) return fermatCache.get(prime);
  const keep = prime > 3n && !forbidden.has(prime) &&
    [2n, 3n, 5n, 7n].every(base =>
      prime === base || powerMod(base, prime - 1n, prime) === 1n);
  if (fermatCache.size >= 120000) fermatCache.clear();
  fermatCache.set(prime, keep);
  return keep;
}

function pathMass(prime, depth = 3) {
  const key = 4n * prime + BigInt(depth);
  if (massCache.has(key)) return massCache.get(key);
  let answer;
  if (depth === 0) {
    answer = ceilDiv(2n * scale, prime + 1n);
  } else {
    let best = 0n;
    let divisor = 1n;
    for (; divisor <= 4n; divisor++) {
      if (ceilDiv(scale, prime * divisor) <= best) break;
      const successor = 2n * prime * divisor - 1n;
      if (admissible(successor)) {
        best = maximum(best, pathMass(successor, depth - 1));
      }
    }
    if (divisor > 4n) best = maximum(best, ceilDiv(scale, 5n * prime));
    answer = ceilDiv(scale + prime * best, prime + 1n);
  }
  if (massCache.size >= 120000) massCache.clear();
  massCache.set(key, answer);
  return answer;
}

function makeTable(spent) {
  const capacity = 6 - spent;
  const end = ceilDiv(4n * scale * BigInt(8 - spent), horizon + 2n);
  const leaves = [];
  for (let exponent = 0; exponent <= capacity; exponent++) {
    for (let w = 2n * 3n ** BigInt(exponent); w <= horizon + 1n; w *= 2n) {
      if (admissible(w - 1n)) leaves.push([w - 1n, exponent]);
    }
  }
  leaves.sort((a, b) => a[0] > b[0] ? -1 : 1);
  let best = Array(capacity + 1).fill(0n);
  const entries = [];
  for (const [prime, cost] of leaves) {
    best = best.map((old, budget) => budget < cost ? old :
      maximum(old, best[budget - cost] + pathMass(prime)));
    entries.push([prime, end + best[capacity]]);
  }
  return {entries: entries.reverse(), end};
}
const tables = Array.from({length: 7}, (_, spent) => makeTable(spent));

function leafBound(spent, threshold) {
  if (spent >= tables.length) return 0n;
  const {entries, end} = tables[spent];
  let low = 0;
  let high = entries.length;
  while (low < high) {
    const mid = Math.floor((low + high) / 2);
    if (entries[mid][0] <= threshold) low = mid + 1;
    else high = mid;
  }
  return low === entries.length ? end : entries[low][1];
}

function possibleSuccessors(tops, low, high, spent) {
  const candidates = [];
  function subsets(start, factor, mask, largestIndex) {
    for (let e = 0; e < 7 - spent; e++) {
      let w = 2n * factor * 3n ** BigInt(e);
      if (w > high + 1n) break;
      while (w <= low + 1n) w *= 2n;
      while (w <= high + 1n) {
        if (admissible(w - 1n)) {
          candidates.push({prime: w - 1n, mask, cost: e, largestIndex});
        }
        w *= 2n;
      }
    }
    for (let index = start; index < tops.length; index++) {
      const extended = factor * tops[index];
      if (2n * extended <= high + 1n) {
        subsets(index + 1, extended, mask | (1 << index),
          largestIndex < 0 ? index : largestIndex);
      }
    }
  }
  if (tops.length >= 31) throw new Error("mask capacity");
  subsets(0, 1n, 0, -1);
  return candidates.sort((a, b) => a.prime < b.prime ? -1 : 1);
}

function childStates({num, den, tops, last, spent}) {
  if (6561n * den <= 4096n * num) return [];
  if (lowerNum * den <= lowerDen * num) throw new Error("uncertified weight");
  const count = BigInt(tops.length);
  function forcesNext(threshold) {
    const leaves = leafBound(spent, threshold);
    return threshold > 2n * count && leaves < scale &&
      num * threshold * scale * lowerDen <
      den * lowerNum * (threshold - 2n * count) * (scale - leaves);
  }
  const low = maximum(last, num * 4096n / (den * 6561n - num * 4096n));
  let end = maximum(low, 2n * count + 1n);
  let steps = 0;
  while (end < horizon && steps < 128 && !forcesNext(end)) {
    end *= 2n;
    steps++;
  }
  if (end >= horizon || steps === 128) throw new Error("uncertified horizon");
  const high = 8n * end < horizon ? 8n * end : horizon - 1n;
  const candidates = possibleSuccessors(tops, low, high, spent);
  const parents = tops.map(() => []);
  for (const c of candidates) {
    if (c.largestIndex >= 0) parents[c.largestIndex].push(c.prime);
  }
  const beyond = ceilDiv(2n * scale, high + 2n);
  function attachmentsCut(threshold) {
    const len=tops.length, budget=6-spent;
    let dp=new Map([[0,0n]]);
    for (const c of candidates) {
      if(c.prime<=threshold || c.mask===0 || c.cost>budget) continue;
      let used=c.mask, count=0;
      while(used){count++;used &= used-1;}
      const raw=pathMass(c.prime)-BigInt(count)*beyond;
      if(raw<=0n)continue;
      const ext=[];
      for(const [code,w] of dp) {
        const mask=code>>2, cost=code&3;
        if((mask&c.mask)!==0 || cost+c.cost>budget)continue;
        const key=((mask|c.mask)<<2)+(cost+c.cost);
        const v=w+raw;
        if(v>(dp.get(key)??-1n))ext.push([key,v]);
      }
      for (const [key,v] of ext) if(v>(dp.get(key)??-1n))dp.set(key,v);
    }
    let total=0n;
    for(const [code,w] of dp)total=maximum(total,BigInt(len)*beyond+w+leafBound(spent+(code&3),threshold));
    return total < scale && num * scale * lowerDen < den * lowerNum * (scale-total);
  }
  const children = [];
  for (const {prime, mask, cost} of candidates) {
    if (prime > end || attachmentsCut(prime - 1n) || forcesNext(prime - 1n)) break;
    children.push({num: num * (prime + 1n), den: den * prime,
      tops: [prime, ...tops.filter((_, index) => !(mask & (1 << index)))],
      last: prime, spent: spent + cost});
  }
  return children;
}

const root = {num: 10221234129378088058880n, den: 6386313003147854759455n,
  tops: [1531n, 991n, 127n, 73n, 43n, 23n], last: 1531n, spent: 4};
let depthMaximum = 0;
let leaves = 0;
const branches = [];
function evaluate(state, depth) {
  if (depth >= 96) throw new Error("uncertified depth");
  depthMaximum = Math.max(depthMaximum, depth);
  let nodes = 1;
  const children = childStates(state);
  if (!children.length) leaves++;
  for (const child of children) {
    const result = evaluate(child, depth + 1);
    if (depth === 0) branches.push([Number(child.last), result]);
    nodes += result;
  }
  return nodes;
}
const nodes = evaluate(root, 0);
console.log(JSON.stringify({precision, nodes, leaves, depthMaximum, branches,
  tableRows: tables.map(table => table.entries.length)}, null, 2));
