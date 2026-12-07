// Replay the compressed data inside the submitted Lean text without calling a SAT solver.
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {resolve} from 'node:path';
import {fileURLToPath} from 'node:url';

const defaultSource = new URL('../research/assembled/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.lean', import.meta.url);
const file = process.argv[2] ? resolve(process.argv[2]) : fileURLToPath(defaultSource);
const bytes = readFileSync(file);
const hash = createHash('sha256').update(bytes).digest('hex');
if (hash !== 'cfdff129fdc0dadd48a814dcf9afad6e0389a3e303f486f37bcab3197823bcdf') {
  throw Error('source checksum differs from the stock-accepted proof');
}
const source = bytes.toString('utf8');
const arrays = new Map([...source.matchAll(/^def (\w+) : Array Nat := #\[([^\]]*)\]/gm)]
  .map(match => [match[1], match[2].split(',').map(BigInt)]));

function decode(prefix, wordWidth, commonWidth, rareWidth, maxLength) {
  const result = [], mask = (1n << wordWidth) - 1n;
  for (let page = 0; arrays.has(prefix+page); ++page) {
    const common = arrays.get(prefix+'A')[page], rare = arrays.get(prefix+'B')[page];
    for (let code of arrays.get(prefix+page)) {
      const row = [];
      while (code > 1n) {
        if (row.length >= maxLength) throw Error('row exceeds its Lean decoding budget');
        let value;
        if ((code & 1n) === 0n) {
          const rank = (code >> 1n) & ((1n << commonWidth)-1n);
          value = (common >> (wordWidth*rank)) & mask;
          code >>= commonWidth+1n;
        } else if ((code & 3n) === 1n) {
          const rank = (code >> 2n) & ((1n << rareWidth)-1n);
          value = (rare >> (wordWidth*rank)) & mask;
          code >>= rareWidth+2n;
        } else {
          value = (code >> 2n) & mask;
          code >>= wordWidth+2n;
        }
        row.push(Number(value));
      }
      if (code !== 1n) throw Error('missing packed row terminator');
      result.push(row);
    }
  }
  return result;
}

function* increasing(n, k, start=0, points=[]) {
  if (k === 0) { yield points; return; }
  for (let i=start; i<=n-k; ++i) yield* increasing(n,k-1,i+1,[...points,i]);
}
const color = (a,b,c) => 256*a+16*b+c;
const endpoint = (tag,a,b) => 4096+color(tag,a,b);
const negative = atom => 2*atom, positive = atom => 2*atom+1;
const key = row => [...row].sort((a,b)=>a-b).join(',');
const geometric = new Map();
function allow(kind, literals) { geometric.set(key(literals),kind); }

for (const [a,b,c,d] of increasing(16,4)) {
  const packet = [color(a,b,c),color(a,b,d),color(a,c,d),color(b,c,d)];
  for (const [i,j,k] of increasing(4,3)) {
    for (const sign of [0,1]) {
      allow('packet', [2*packet[i]+sign,2*packet[j]+1-sign,2*packet[k]+sign]);
    }
  }
  allow('true four chain', [negative(color(a,b,c)),negative(color(b,c,d)),positive(endpoint(3,a,d))]);
  allow('false four chain',[positive(color(a,b,c)),positive(color(b,c,d)),positive(endpoint(2,a,d))]);
}
for (const [a,b,c,d,e] of increasing(16,5)) {
  const chain = [color(a,b,c),color(b,c,d),color(c,d,e)];
  allow('no true five',chain.map(negative));
  allow('false five chain',[...chain.map(positive),positive(endpoint(4,a,e))]);
}
for (const [a,b,c,d,e,f] of increasing(16,6)) {
  allow('no false six',[color(a,b,c),color(b,c,d),color(c,d,e),color(d,e,f)].map(positive));
}
for (const [a,b,c] of increasing(16,3)) {
  allow('true three chain',[negative(color(a,b,c)),positive(endpoint(1,a,c))]);
}
for (const [a,b] of increasing(16,2)) {
  allow('no joined four-four',[negative(endpoint(2,a,b)),negative(endpoint(3,a,b))]);
  allow('no joined three-five',[negative(endpoint(1,a,b)),negative(endpoint(4,a,b))]);
}
const units = [[6,7,8,0],[7,8,9,0],[5,6,7,1],[8,9,10,1],[12,13,14,0],
  [6,9,11,1],[1,2,3,0],[7,8,11,0],[5,6,9,1],[11,13,14,1],[7,9,12,1]];
for (const [a,b,c,sign] of units) allow('given sign',[2*color(a,b,c)+sign]);

const clauses = decode('lit',10n,5n,6n,18);
const hints = decode('reason',11n,6n,7n,104);
const baseCount = clauses.length-hints.length;
const physical = arrays.get('physical').map(Number), kinds = {};
for (let i=0; i<baseCount; ++i) {
  const row = clauses[i].map(lit=>2*physical[Math.floor(lit/2)]+lit%2);
  const kind = geometric.get(key(row));
  if (!kind) throw Error('unjustified geometric input '+i);
  kinds[kind] = (kinds[kind]??0)+1;
}
let unitPropagations = 0;
for (let h=0; h<hints.length; ++h) {
  const id = baseCount+h, falsified = new Set(clauses[id]), reasons = hints[h];
  if (reasons.length === 0) throw Error('missing conflict');
  for (let step=0; step<reasons.length; ++step) {
    const antecedent = reasons[step];
    if (antecedent >= id) throw Error('forward clause reference');
    const row = clauses[antecedent];
    if (row.some(lit=>falsified.has(lit^1))) throw Error('antecedent already satisfied');
    const free = row.filter(lit=>!falsified.has(lit));
    if (step === reasons.length-1) {
      if (free.length !== 0) throw Error('final antecedent gives no conflict');
    } else {
      if (free.length !== 1) throw Error('antecedent gives no unit implication');
      falsified.add(free[0]^1);
      ++unitPropagations;
    }
  }
}
if (clauses.at(-1).length) throw Error('final clause is nonempty');
console.log(JSON.stringify({hash,bytes:bytes.length,physicalAtoms:physical.length,
  geometricClauses:baseCount,derivedClauses:hints.length,unitPropagations,
  referencedHints:unitPropagations+hints.length,geometricClauseKinds:kinds,
  availableClauses:geometric.size,finalClause:clauses.at(-1)},null,2));
