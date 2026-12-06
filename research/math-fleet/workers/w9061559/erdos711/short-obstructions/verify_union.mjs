// A separate wheel enumeration of the translated caps.
// Usage: node verify_union.mjs translation-templates.dat
import { readFileSync } from 'node:fs';
import assert from 'node:assert/strict';

const period = 223092870;
const wheel = 30030;
const baseline = 100;
const templates = readFileSync(process.argv[2], 'utf8').trim().split('\n').map(line => {
  const [count, ...numbers] = line.trim().split(/\s+/).map(Number);
  assert.equal(numbers.length, 2 * count);
  const rows = Array.from({length: count}, (_, i) => numbers.slice(2*i, 2*i+2));
  const d = rows.map(([h]) => baseline + h);
  assert(d.every(n => n >= 1) && Math.max(...d) === baseline && new Set(d).size === count);
  const level = [0, 1, 2].map(j => [...new Set(rows.map(([, x], i) => x + j*d[i]))]);
  const left = Math.max(...rows.map(([, x], i) => x - d[i]));
  const right = Math.min(...rows.map(([, x], i) => x + 3*d[i]));
  assert(left < Math.min(...level[0]) && Math.max(...level[2]) < right);
  assert(Math.max(...level[0]) < Math.min(...level[1]) && Math.max(...level[1]) < Math.min(...level[2]));
  assert(level.reduce((s, positions) => s + positions.length, 0) < count);
  const loss = 4*baseline - (right-left+1);
  const span = Math.max(...d) - Math.min(...d);
  const masks = [];
  for (let p=2; p<=span; ++p) {
    if (Array.from({length:Math.floor(Math.sqrt(p))-1}, (_,i)=>i+2).some(v=>p%v===0)) continue;
    let power = p;
    while (power*p <= span) power *= p;
    const ok = Array.from({length: power}, (_,r) => {
      for (let q=p; q<=power; q*=p) {
        const divisors = rows.filter(([h]) => (r+h)%q === 0);
        if (divisors.length && divisors.some(([,x]) => (x-divisors[0][1])%q !== 0)) return false;
      }
      return true;
    });
    let q=1;
    while (!ok.every((b,i) => b === ok[i%q])) q *= p;
    assert(period % q === 0);
    if (q > 1 || !ok[0]) masks.push([q, ok.slice(0,q)]);
  }
  const before = masks.filter(([q]) => wheel % q === 0);
  const after = masks.filter(([q]) => wheel % q !== 0);
  const residues = Array.from({length:wheel}, (_,i)=>i).filter(i=>before.every(([q,s])=>s[i%q]));
  return {loss, residues, after};
});

let deficit = 4*99-285, first=-1, last=-1, maxGap=0, accepted=0;
const maxima=[], argumentsOfMax=[], ends=[];
for (let cycle=0; cycle<2; ++cycle) {
  let high=0, at=0;
  const chunk=2000000;
  for (let lo=0; lo<period; lo+=chunk) {
    const hi=Math.min(period,lo+chunk), best=new Uint8Array(hi-lo).fill(255);
    for (const {loss,residues,after} of templates) for (const r of residues) {
      for (let t=lo+(r-lo%wheel+wheel)%wheel; t<hi; t+=wheel) {
        if (after.every(([q,s])=>s[t%q])) best[t-lo]=Math.min(best[t-lo],loss);
      }
    }
    for (let i=0; i<best.length; ++i) {
      const t=lo+i, n=t+cycle*period;
      if (n<baseline) continue;
      deficit+=4;
      if (best[i]<255) {
        deficit=Math.min(deficit,best[i]);
        if (cycle===1) {
          if (first<0) first=t;
          if (last>=0) maxGap=Math.max(maxGap,t-last);
          last=t; ++accepted;
        }
      }
      if (deficit>high) { high=deficit; at=n; }
    }
  }
  maxima.push(high); argumentsOfMax.push(at); ends.push(deficit);
}
const wrap=period+first-last;
assert.deepEqual(maxima,[1827,1827]);
assert.deepEqual(ends,[379,379]);
console.log(JSON.stringify({templates:templates.length,period,accepted,first,last,wrap,
  maxGap:Math.max(maxGap,wrap),maxima,argumentsOfMax,ends}));
