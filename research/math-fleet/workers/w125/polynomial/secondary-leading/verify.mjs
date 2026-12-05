import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
const data = JSON.parse(readFileSync(process.argv[2], 'utf8'));
const bound = data.bound;
const scale = 100000000n;
const counts = {};
const hash = createHash('sha256');
for (const [a,b] of [[4,8],[10,5],[20,2]]) {
  const expected = new Map(data.candidates[String(a)]);
  let accepted = 0;
  for (let t=-bound; t<=bound; t++) {
    if (t===0) continue;
    const magnitude = BigInt(a*t);
    const s = String(a*bound).length+2;
    const baseline = BigInt(b)*10n**BigInt(s);
    const possibilities = new Map();
    for (const side of [-1n,1n]) {
      const low = ((baseline+magnitude)*scale + side)/9n;
      const padded = String(low).padStart(s+8,'0');
      if (padded.length!==s+8) throw new Error('wrong width');
      let previous = b;
      let value = 0;
      for (let i=0; i<s+5; i++) {
        const digit = padded.charCodeAt(i)-48;
        const edge = Math.abs(digit-previous);
        if (i<s+1) value = value*10+edge;
        else if (edge!==0) throw new Error('unstable limit');
        previous=digit;
      }
      const product=5*value;
      const root=BigInt(Math.floor(Math.sqrt(product)));
      if (root*root===BigInt(product)) possibilities.set(previous,value);
    }
    const actual = [...possibilities.entries()].sort((x,y)=>x[0]-y[0]);
    const want = (expected.get(t) || []).slice().sort((x,y)=>x[0]-y[0]);
    if (JSON.stringify(actual)!==JSON.stringify(want)) throw new Error('mismatch at '+[a,t]);
    if (actual.length) {
      accepted++;
      hash.update(JSON.stringify([a,t,actual])+'\n');
    }
  }
  if (accepted!==expected.size) throw new Error('extra keys');
  counts[a]=accepted;
}
console.log(JSON.stringify({bound,counts,survivor_digest:hash.digest('hex')}));
