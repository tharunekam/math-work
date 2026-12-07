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
    let total = leafBound(spent, threshold);
    for (const group of parents) {
      let best = beyond;
      for (const prime of group) {
        if (prime <= threshold) continue;
        if (ceilDiv(2n * scale, prime + 1n) <= best) break;
        best = maximum(best, pathMass(prime));
      }
      total += best;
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

const root = {num: 10221234129378088058880n, den: 6386313003147854759455n,
  tops: [1531n, 991n, 127n, 73n, 43n, 23n], last: 1531n, spent: 4};
import {readFileSync, writeFileSync} from 'node:fs';
const semantic = readFileSync(process.argv[2], 'utf8').replace(/\nend Prefix991\s*$/, '\n');
const numeral = s => '(' + [s.num,s.den,'['+s.tops.join(',')+']',s.last,s.spent].join(',')+ ')';
const tablesText = '['+tables.map(t=>'(['+t.entries.map(([x,y])=>'('+x+','+y+')').join(',')+'],'+t.end+')').join(',\n')+']';
const opts = 'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n';
let out = semantic;
out += '\nprivate def tab : List (List (ℕ × ℕ) × ℕ) := '+tablesText+'\n';
out += '\n'+opts+'private def tabCheck : { _u : Unit // SharpCheck.tablesOf 8 '+precision+' = tab } := ⟨(), by decide +kernel⟩\n';
out += '\nprivate abbrev Bundle := { s : State // Covers s }\n\nprivate def step (s : State) (ports : List Bundle)\n    (h : FastSharp.runOf 12 8 '+precision+' tab (ports.map Subtype.val)\n      s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 ≠ 0) : Bundle := by\n  refine ⟨s, of_check (bits := '+precision+') (by decide) tabCheck.2 ?_ h⟩\n  intro u hu\n  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hu\n  exact b.2\n';
let index=0,nodes=0,leafCount=0,depthMaximum=0;
function add(s,rootNode,depth){
 nodes++; depthMaximum=Math.max(depthMaximum,depth); if(depth>=96)throw Error('uncertified depth');
 const children=childStates(s); if(!children.length)leafCount++;
 let cost=1,ports=[]; for(const child of children){const r=add(child,false,depth+1);cost+=r.cost;ports.push(...r.ports)}
 if(cost<1024 && depth!==1 && !rootNode)return {cost,ports};
 const nm='chunk'+(index++);out+='\n'+opts+'private def '+nm+' : Bundle :=\n  step '+(rootNode?'root':numeral(s))+' ['+ports.join(',')+'] (by decide +kernel)\n';return {cost:0,ports:[nm]};
}
const end=add(root,true,0);
out+='\nend Prefix991\n\ntheorem OMA.solution : '+semantic.match(/private theorem close \(h : Covers root\) : (\S+) := by/)[1]+' :=\n  Prefix991.close Prefix991.'+end.ports[0]+'.2\n';
writeFileSync(process.argv[3],out);console.log(JSON.stringify({nodes,leafCount,depthMaximum,checks:index,bytes:Buffer.byteLength(out)}));
