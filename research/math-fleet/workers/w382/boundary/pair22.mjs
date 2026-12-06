import {readFileSync, writeFileSync, mkdirSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {join} from 'node:path';

function tripleBans(word) {
  const x = BigInt(word);
  let banned = 0n;
  for (let d = 1n; d <= 22n; d++) {
    banned |= (x << d) & (x << (2n*d)) & (x << (3n*d));
  }
  return Number(banned >> 45n);
}

function reverse45(word) {
  let r = 0;
  for (let i = 0; i < 45; i++) {
    r = 2*r + word%2;
    word = Math.floor(word/2);
  }
  return r;
}

function checkBoundary(words) {
  const size = 2**22;
  const set = new Set(words);
  if (words.length !== 265779 || set.size !== words.length) throw Error('catalogue size');
  const low = [], reversed = [], bans = [], reversedBans = [], sums = new Uint32Array(size);
  for (const word of words) {
    if (!Number.isSafeInteger(word) || word < 0 || word >= 2**45) throw Error('mask width');
    const w = BigInt(word);
    let v = w, count = 0;
    while (v) { v &= v-1n; count++; }
    if (count !== 22) throw Error('mask population');
    for (let d = 1n; 3n*d < 45n; d++) {
      if (w & (w>>d) & (w>>(2n*d)) & (w>>(3n*d))) throw Error('internal progression');
    }
    const rev = reverse45(word);
    if (reverse45(rev) !== word || !set.has(rev)) throw Error('reflection closure');
    low.push(word%size);
    reversed.push(rev%size);
    bans.push(tripleBans(word));
    reversedBans.push(tripleBans(rev));
    sums[word%size]++;
  }

  // After pass k, sum over submasks that may differ in the lowest k positions.
  for (let stride = 1; stride < size; stride *= 2)
    for (let base = 0; base < size; base += 2*stride)
      for (let j = base + stride; j < base + 2*stride; j++) sums[j] += sums[j-stride];

  const exceptions = [], witnesses = [];
  let maxPartners = 0, predicted = 0, bidirectional = 0;
  for (let i = 0; i < words.length; i++) {
    const partners = sums[(size-1)^bans[i]];
    if (!partners) continue;
    exceptions.push(words[i]);
    maxPartners = Math.max(maxPartners, partners);
    predicted += partners;
    let seen = 0;
    for (let j = 0; j < words.length; j++) {
      if (low[j] & bans[i]) continue;
      seen++;
      const collision = reversed[i] & reversedBans[j];
      if (!collision) { bidirectional++; continue; }

      // Recover the actual row in increasing original board coordinates.
      const start = 44 - (31-Math.clz32(collision & -collision));
      const board = BigInt(words[i]) | (BigInt(words[j])<<45n);
      let step = 1;
      for (; step <= 22; step++) {
        if (start+step < 45 || start+3*step >= 90) continue;
        const d = BigInt(step);
        const positions = (1n|(1n<<d)|(1n<<(2n*d))|(1n<<(3n*d))) << BigInt(start);
        if ((board & positions) === positions) break;
      }
      if (step > 22) throw Error('missing original crossing progression');
      witnesses.push([words[i], words[j], start, step]);
    }
    if (seen !== partners) throw Error('zeta count disagrees with direct scan');
  }
  exceptions.sort((a,b)=>a-b);
  witnesses.sort((a,b)=>a[0]-b[0] || a[1]-b[1]);
  const report = {
    population: 22, width: 45, words: words.length, pairs: words.length**2,
    distinct_bans: new Set(bans).size, exceptional_left_words: exceptions.length,
    maximum_forward_partners: maxPartners, forward_survivors: predicted,
    bidirectional_survivors: bidirectional, original_witnesses: witnesses.length,
    first_exception: exceptions[0], last_exception: exceptions[exceptions.length-1],
    coordinates: '0 through 89 inclusive; each witness is start, step for four increasing selected sites',
  };
  if (predicted !== 4110 || witnesses.length !== predicted || bidirectional !== 0 ||
      exceptions.length !== 348) throw Error(JSON.stringify(report));
  return {report, exceptions, witnesses};
}

const [input, output] = process.argv.slice(2);
if (!input || !output) throw Error('usage: node pair22.mjs population22.u64le OUTPUT_DIR');
const bytes = readFileSync(input);
const digest = createHash('sha256').update(bytes).digest('hex');
if (digest !== 'cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0') throw Error('catalogue sha256 '+digest);
const words = Array.from({length: bytes.length / 8}, (_,i)=>Number(bytes.readBigUInt64LE(i*8)));
const {report, exceptions, witnesses} = checkBoundary(words);
mkdirSync(output, {recursive: true});
writeFileSync(join(output,'pair22.json'), JSON.stringify(report,null,2)+'\n');
writeFileSync(join(output,'exception22.txt'), exceptions.join('\n')+'\n');
writeFileSync(join(output,'witness22.tsv'), 'left\tright\tstart\tstep\n'+witnesses.map(w=>w.join('\t')).join('\n')+'\n');
console.log(JSON.stringify(report));
