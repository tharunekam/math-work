import { readFileSync } from 'node:fs';

const d = JSON.parse(readFileSync(new URL('rounded-unit-grid.json', import.meta.url), 'utf8'));
const K = d.K.map(BigInt);
const W = d.W.map(BigInt);
const G = d.G.map(BigInt);
const J = d.J;
const H = BigInt(d.H);
const N = K[0];
const cap = K.map(x => x ** 3n);
const T = cap.map(x => 2n * x);
const width = K.slice(0, J).map((x, j) => x - K[j+1]);

if (K.length !== J+1 || W.length !== J || G.length !== J+1 ||
    K[0] !== 2n**88n || K[J] !== 2n**69n || width.some(n => n <= 0n) ||
    G.some((x,i) => i > 0 && x < G[i-1])) throw Error('invalid rank or test endpoints');
const M = W.reduce((m,x) => m > x ? m : x) ** 4n;
let Q = 0n, S = 0n, C = (T[J]+H) * G[J]**2n;
const rows = [];
for (let j = 0; j < J; j++) {
  Q += width[j] * W[j]**4n;
  C += (T[j]-T[j+1]) * G[j]**2n;
  let row = 0n;
  for (let k = 0; k < J; k++) {
    const base = Math.min(j,k);
    let level = Math.min(J,base+2);
    while (level >= 0 && T[level] < cap[j]+cap[k]) level--;
    if (level < 0 || (level < J && cap[j]+cap[k] <= T[level+1])) throw Error('incorrect level');
    row += width[j] * width[k] * (W[j]**2n+W[k]**2n) * G[level];
  }
  rows.push(row.toString());
  S += row;
}
const cost = (H*H*8n*Q + 16n*N**3n*M*H)*C;
const signal2 = (H*S)**2n;
for (const [field,actual] of Object.entries({rankQuartic:Q,testCost:C,signal:S,maxFourth:M,cost,squaredSignal:signal2})) {
  if (BigInt(d[field]) !== actual) throw Error('incorrect '+field);
}
if (rows.some((s,i) => s !== d.rows[i]) || !(cost < signal2)) throw Error('numerical comparison failed');
console.log(JSON.stringify({J, lowerRank:K[J].toString(), upperRank:N.toString(), signalPerMillionCost:(1000000n*signal2/cost).toString(), pairs:J*J}));
