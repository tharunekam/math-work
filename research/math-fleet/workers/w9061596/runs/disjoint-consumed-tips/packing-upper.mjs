// Replays the published SharpCheck recurrence for the registered 1471/1531 prefix.
// Run with Node.js 18 or later. All tests on weights and states use exact integers.
const [depthBound, fan, reach, precision] = process.argv.slice(2).map(Number);
if (depthBound<1 || ![fan,reach,precision].every(x=>Number.isSafeInteger(x) && x>0)) throw Error('invalid bounds');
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
  const keep = (prime<=7n || (prime%3n!==0n && prime%5n!==0n && prime%7n!==0n)) && prime > 3n && !forbidden.has(prime) &&
    [2n, 3n, 5n, 7n].every(base =>
      prime === base || powerMod(base, prime - 1n, prime) === 1n);
  if (fermatCache.size >= 120000) fermatCache.clear();
  fermatCache.set(prime, keep);
  return keep;
}

function pathMass(prime, depth = depthBound) {
  const key = BigInt(depthBound+1) * prime + BigInt(depth);
  if (massCache.has(key)) return massCache.get(key);
  let answer;
  if (depth === 0) {
    answer = ceilDiv(2n * scale, prime + 1n);
  } else {
    let best = 0n;
    let divisor = 1n;
    for (; divisor <= BigInt(fan); divisor++) {
      if (ceilDiv(scale, prime * divisor) <= best) break;
      const successor = 2n * prime * divisor - 1n;
      if (admissible(successor)) {
        best = maximum(best, pathMass(successor, depth - 1));
      }
    }
    if (divisor > BigInt(fan)) best = maximum(best, ceilDiv(scale, BigInt(fan+1) * prime));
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
  const high = BigInt(reach) * end < horizon ? BigInt(reach) * end : horizon - 1n;
  const candidates = possibleSuccessors(tops, low, high, spent);
  const parents = tops.map(() => []);
  for (const c of candidates) {
    if (c.largestIndex >= 0) parents[c.largestIndex].push(c.prime);
  }
  const beyond = ceilDiv(2n * scale, high + 2n);
  function attachmentsCut(threshold) {
    const b = 6 - spent;
    const countMasks = 1 << tops.length;
    const pop = Array(countMasks).fill(0);
    for (let m=1;m<countMasks;m++) pop[m]=pop[m>>1]+(m&1);
    const choices = new Map();
    for (const c of candidates) {
      if (!c.mask || c.prime <= threshold || c.cost > b) continue;
      const key = c.mask*(b+1)+c.cost;
      const old = choices.get(key) || 0n;
      if (ceilDiv(2n*scale,c.prime+1n) <= old) continue;
      choices.set(key,maximum(old,pathMass(c.prime)));
    }
    const dp=new Map([[0,0n]]);
    for (const [key,weight] of choices) {
      const mask = Math.floor(key/(b+1)), cost=key%(b+1);
      for (const [dkey,val] of [...dp]) {
        const used=Math.floor(dkey/(b+1)), paid=dkey%(b+1);
        if ((mask&used) || paid+cost>b) continue;
        const target=(mask|used)*(b+1)+paid+cost;
        dp.set(target,maximum(dp.get(target)||0n,val+weight));
      }
    }
    let total=0n;
    for (const [key,w] of dp) {
       const used=Math.floor(key/(b+1)), paid=key%(b+1);
       // Use the original tail allowance for all leaves above the horizon.
       const tailAdjustment=ceilDiv(4n*scale*BigInt(8-spent),horizon+2n)-ceilDiv(4n*scale*BigInt(8-spent-paid),horizon+2n);
       total=maximum(total, w + BigInt(tops.length-pop[used])*beyond + leafBound(spent+paid,threshold) + tailAdjustment);
    }
    return total < scale && num * scale * lowerDen <
      den * lowerNum * (scale - total);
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

const root = {num: 15166992579077162926080n, den: 9479582671675574521855n,
  tops: [1531n, 1471n, 127n, 73n, 43n, 31n], last: 1531n, spent: 4};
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
console.log(JSON.stringify({depthBound,fan,reach,precision, nodes, leaves, depthMaximum, branches,
  tableRows: tables.map(table => table.entries.length)}, null, 2));
