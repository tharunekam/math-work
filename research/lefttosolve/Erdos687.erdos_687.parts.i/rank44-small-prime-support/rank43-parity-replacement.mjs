import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

function popcount(mask) {
  let count = 0;
  while (mask) {
    mask &= mask - 1n;
    count++;
  }
  return count;
}

function primeList(top) {
  const primes = [];
  for (let p = 3; p <= top; p += 2) {
    if (primes.every(q => q*q > p || p % q !== 0)) primes.push(p);
  }
  return primes;
}

function optionsForHoles(holes, available) {
  const options = [];
  for (const p of available) {
    const buckets = new Map();
    for (const [index, position] of holes.entries()) {
      const residue = ((position % p) + p) % p;
      buckets.set(residue, (buckets.get(residue) ?? 0n) | (1n << BigInt(index)));
    }
    const masks = [...buckets.values()].filter(mask => popcount(mask) >= 2);
    masks.sort((a, b) => popcount(b) - popcount(a));
    if (masks.length) options.push({p, masks, maximum: popcount(masks[0])});
  }
  return options.sort((a, b) => b.maximum - a.maximum || a.p - b.p);
}

function exactSearch(holes, options, initialBudget = 5) {
  let nodes = 0;
  function visit(uncovered, stock, budget, index) {
    nodes++;
    if (stock <= budget) return true;
    if (budget === 0 || index === options.length) return false;
    const gains = options.slice(index).map(({masks}) => {
      let best = 0;
      for (const mask of masks) best = Math.max(best, popcount(mask & uncovered));
      return Math.max(0, best - 1);
    }).sort((a, b) => b - a);
    const saving = gains.slice(0, budget).reduce((sum, gain) => sum + gain, 0);
    if (stock - budget > saving) return false;

    for (const mask of options[index].masks) {
      const covered = popcount(mask & uncovered);
      if (covered >= 2 && visit(uncovered & ~mask, stock - covered, budget - 1, index + 1)) return true;
    }
    return visit(uncovered, stock, budget, index + 1);
  }
  const found = visit((1n << BigInt(holes.length)) - 1n, holes.length, initialBudget, 0);
  return {nodes, found};
}

function jointLower(base,budget) {
  const points = Array.from({length:305},(_,h)=>h);
  const holes = points.filter(h=>base.every(([p,r])=>h%p!==r));
  const primes = primeList(305);
  const options = optionsForHoles(holes,primes);
  const old = new Set(base.map(([p])=>p));
  const known = new Map();
  const stats = {budget,nodes:0,oldCountPrunes:0,capacityPrunes:0,terminalPrunes:0,unknown:0};
  function state(chosen,slots) {
    const key = chosen.map(([p,r])=>p+'-'+r).join('_');
    if (known.has(key)) return known.get(key);
    const used = new Set(chosen.map(([p])=>p));
    const removed = chosen.filter(([p])=>old.has(p)).length;
    if (removed >= budget) return {tooManyOld:true};
    const retained = [...base.filter(([p])=>!used.has(p)),...chosen];
    const residual = points.filter(h=>retained.every(([p,r])=>h%p!==r));
    const gains = [];
    for (const p of primes) {
      if (used.has(p)) continue;
      const counts = new Uint16Array(p);
      let max = 0;
      for (const h of residual) max = Math.max(max,++counts[h%p]);
      gains.push(Math.max(0,max - 1));
    }
    gains.sort((a,b)=>b-a);
    const cap = slots+gains.slice(0,slots).reduce((sum,v)=>sum+v,0);
    const out={residual, cap, used};
    if(known.size<300000)known.set(key,out);
    return out;
  }
  function visit(mask,stock,slots,index,chosen) {
    stats.nodes++;
    if(slots<=8 || stock<=slots) {
      const s = state(chosen,slots);
      if(s.tooManyOld){stats.oldCountPrunes++;return;}
      if(s.residual.length>s.cap){stats.capacityPrunes++;return;}
      if(stock<=slots) {
        const opt = optionsForHoles(s.residual,primes.filter(p=>!s.used.has(p)));
        if(exactSearch(s.residual,opt,slots).found)stats.unknown++;
        else stats.terminalPrunes++;
        return;
      }
    }
    if(!slots || index===options.length)return;
    const gains=options.slice(index).map(({masks})=>Math.max(0,...masks.map(m=>popcount(m&mask)-1))).sort((a,b)=>b-a);
    if(stock-slots>gains.slice(0,slots).reduce((sum,v)=>sum+v,0))return;
    const o=options[index];
    for(const m of o.masks){const k=popcount(mask&m);if(k<2)continue;
      const h=holes.find((v,i)=>(m&(1n<<BigInt(i)))!==0n);
      visit(mask&~m,stock-k,slots-1,index+1,[...chosen,[o.p,h%o.p]]);
    }
    visit(mask,stock,slots,index+1,chosen);
  }
  visit((1n<<BigInt(holes.length))-1n,holes.length,budget,0,[]);
  return stats;
}

const cert=JSON.parse(readFileSync(new URL('./rank43-four-row-edits.json', import.meta.url),'utf8'));
const expected=[
  {
    "budget": 12,
    "nodes": 876,
    "oldCountPrunes": 0,
    "capacityPrunes": 516,
    "terminalPrunes": 0,
    "unknown": 0
  },
  {
    "budget": 13,
    "nodes": 10751,
    "oldCountPrunes": 0,
    "capacityPrunes": 6816,
    "terminalPrunes": 0,
    "unknown": 0
  },
  {
    "budget": 14,
    "nodes": 205823,
    "oldCountPrunes": 0,
    "capacityPrunes": 124862,
    "terminalPrunes": 0,
    "unknown": 0
  }
];
for (const entry of expected) {
  const actual=jointLower(cert.reversed_parity.original_odd_rows, entry.budget);
  assert.deepEqual(actual,entry);
  console.log(JSON.stringify(actual));
}
