import { execFileSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const area = dirname(fileURLToPath(import.meta.url));
const [w402, candidate, mode] = process.argv.slice(2);
if (mode && mode !== '--guarded') throw Error('expected --guarded');
const guarded = mode === '--guarded';
if (!w402 || !candidate) throw Error('usage: node replay.mjs W402_WORKER CANDIDATE');
const base = pathToFileURL(resolve(w402, 'longest-path/complete') + '/');
const { verifyDirect } = await import(new URL('direct/verify.mjs', base));
const { expandBank } = await import(new URL('direct/packed/permutations.mjs', base));
const { unpackWire } = await import(new URL('direct/packed/wire.mjs', base));
const codes = JSON.parse(execFileSync(process.env.PYTHON || 'python3', [join(area, 'physical_codes.py'), candidate],
  {maxBuffer: 16 * 1024 * 1024}));

function popcount(mask) {
  let n = 0;
  for (; mask; mask &= mask - 1) n++;
  return n;
}

function signatures(rows, marks, degrees, radix = 32) {
  return rows.map(mask => {
    let result = 0;
    for (let bits = mask; bits; bits &= bits - 1) {
      const v = 31 - Math.clz32(bits & -bits);
      const degree = degrees[v];
      result += (degree >= 1 ? 1 : 0) + (degree >= 2 ? radix : 0) +
        (degree >= 3 ? radix ** 2 : 0) + (degree >= 4 ? radix ** 3 : 0) +
        (((marks >>> v) & 1) * radix ** 4);
    }
    return result;
  });
}

function fits(lower, upper, score) {
  for (let k = 0; k < 5; k++) {
    if (score) score.scalarFieldTests++;
    if (((lower >>> (5 * k)) & 31) > ((upper >>> (5 * k)) & 31)) return false;
  }
  return true;
}

function validEmbedding(oldRows, oldMarks, rows, marks, image) {
  if (new Set(image).size !== oldRows.length) throw Error('embedding repeats a vertex');
  for (let i = 0; i < oldRows.length; i++) {
    const v = image[i];
    if (v < 0 || v >= rows.length || (((oldMarks >>> i) & 1) && !((marks >>> v) & 1))) {
      throw Error('embedding misses a vertex or mark');
    }
    for (let j = 0; j < oldRows.length; j++) {
      if (((oldRows[i] >>> j) & 1) && !((rows[v] >>> image[j]) & 1)) throw Error('lost edge');
    }
  }
}

function checkOrder(order, wire, bank) {
  const score = {order, embeddings: 0, identity: 0, reverse: 0, mixed: 0, placements: 0,
    domainComparisons: 0, baselinePop: 0, baselineBitIterations: 0,
    cachedPop: 0, cachedBitIterations: 0, retained: 0, identical: 0};
  if (guarded) Object.assign(score, {guardedComparisons: 0, scalarFieldTests: 0});
  function count(mask, method) {
    const n = popcount(mask);
    score[method + 'Pop']++;
    score[method + 'BitIterations'] += n;
    return n;
  }
  function reuse(event, earlier, oldRows, oldMarks, rows, marks, reference) {
    score.embeddings++;
    let code = BigInt(codes[order][event]);
    if (oldRows.length <= rows.length && (oldMarks & marks) === oldMarks &&
        oldRows.every((row, i) => (row & rows[i]) === row)) {
      score.identity++;
      return;
    }
    if (code === 0n) throw Error('an identity code failed the inclusion check');
    if (code === 1n) {
      validEmbedding(oldRows, oldMarks, rows, marks, oldRows.map((_, i) => i < order ? order - 1 - i : i));
      score.reverse++;
      return;
    }
    score.mixed++;
    code -= 2n;
    const sd = oldRows.map(popcount), td = rows.map(popcount);
    const ss = signatures(oldRows, oldMarks, sd), ts = signatures(rows, marks, td);
    const sourceGuarded = guarded && signatures(oldRows, oldMarks, sd, 64);
    const targetGuarded = guarded && signatures(rows, marks, td, 64);
    function accepts(v, w) {
      const scalar = fits(ss[v], ts[w], guarded && score);
      if (!guarded) return scalar;
      const marker = 0x20820820;
      const result = ((targetGuarded[w] + marker - sourceGuarded[v]) & marker) === marker;
      score.guardedComparisons++;
      if (result !== scalar) throw Error('six-bit signature disagrees with the five scalar tests');
      return result;
    }
    let domains = oldRows.map((_, v) => {
      let mask = 0;
      for (let w = 0; w < rows.length; w++) {
        if ((v < order) === (w < order) && sd[v] <= td[w] &&
            (!(oldMarks & (1 << v)) || (marks & (1 << w))) && accepts(v, w)) mask |= 1 << w;
      }
      return {v, mask, degree: sd[v], width: count(mask, 'cached')};
    });
    const actual = Array(oldRows.length);
    while (domains.length) {
      let referenceChoice = domains[0], cachedChoice = domains[0];
      for (const domain of domains.slice(1)) {
        const left = count(referenceChoice.mask, 'baseline'), right = count(domain.mask, 'baseline');
        score.domainComparisons++;
        if (right < left || (right === left && domain.degree > referenceChoice.degree)) referenceChoice = domain;
        if (domain.width < cachedChoice.width ||
            (domain.width === cachedChoice.width && domain.degree > cachedChoice.degree)) cachedChoice = domain;
      }
      if (referenceChoice.v !== cachedChoice.v || count(referenceChoice.mask, 'baseline') !== cachedChoice.width) {
        throw Error('domain selection changed');
      }
      score.placements++;
      const width = BigInt(cachedChoice.width);
      const rank = Number(code % width);
      code /= width;
      let remaining = cachedChoice.mask;
      for (let i = 0; i < rank; i++) remaining &= remaining - 1;
      const bit = remaining & -remaining, target = 31 - Math.clz32(bit);
      if (!bit) throw Error('decoded rank points to an empty domain');
      actual[cachedChoice.v] = target;

      const next = [];
      for (const domain of domains) {
        if (domain.v === cachedChoice.v) continue;
        const available = domain.mask & ~bit;
        const neighbor = (oldRows[cachedChoice.v] & (1 << domain.v)) !== 0;
        const mask = neighbor ? available & rows[target] : available;
        let width;
        if (mask === available) {
          width = domain.width - ((domain.mask & bit) ? 1 : 0);
          score.retained++;
        } else {
          width = count(mask, 'cached');
        }
        if (width !== popcount(mask)) throw Error('cached cardinality changed');
        next.push({...domain, mask, width});
      }
      domains = next;
    }
    validEmbedding(oldRows, oldMarks, rows, marks, actual);
    if (!actual.every((v, i) => v === reference[i])) throw Error('image differs from the archived witness');
    score.identical++;
  }
  const result = verifyDirect(order, wire, bank, {reuse});
  if (score.embeddings !== result.embeddings || score.identical !== score.mixed) throw Error('incomplete replay');
  return score;
}

const rows = [];
for (let n = 3; n <= 21; n++) {
  const path = new URL('direct/packed/order' + String(n).padStart(2, '0') + '.json', base);
  const packed = JSON.parse(readFileSync(path));
  rows.push(checkOrder(n, unpackWire(Buffer.from(packed.wire, 'base64')),
    expandBank(n, Buffer.from(packed.bank, 'base64'))));
}
console.log(JSON.stringify(rows, null, 2));
