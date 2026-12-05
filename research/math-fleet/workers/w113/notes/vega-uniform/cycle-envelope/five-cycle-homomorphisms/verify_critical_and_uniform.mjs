import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function countBits(mask) {
  let count = 0;
  while (mask) {
    count++;
    mask &= mask - 1;
  }
  return count;
}

function exactUniform(rows) {
  const size = 2 ** rows.length;
  const cardinality = new Array(size).fill(0);
  const edges = new Array(size).fill(0);
  for (let mask = 1; mask < size; mask++) {
    const v = 31 - Math.clz32(mask & -mask);
    const smaller = mask & (mask - 1);
    cardinality[mask] = 1 + cardinality[smaller];
    edges[mask] = edges[smaller] + cardinality[smaller & rows[v]];
  }

  const results = [];
  for (let support = 1; support < size; support++) {
    const n = cardinality[support];
    const filledCount = Math.floor(n / 2);
    let minimum = Infinity;
    let witnesses = [];
    let endpoints = 0;
    function record(numerator, full, pivot) {
      endpoints++;
      if (numerator < minimum) {
        minimum = numerator;
        witnesses = [];
      }
      if (numerator === minimum) witnesses.push([full, pivot]);
    }

    for (let full = support; ; full = (full - 1) & support) {
      if (cardinality[full] === filledCount) {
        if (n % 2 === 0) {
          record(2 * edges[full], full, -1);
        } else {
          for (let choices = support ^ full; choices; choices &= choices - 1) {
            const p = 31 - Math.clz32(choices & -choices);
            record(2 * edges[full] + cardinality[rows[p] & full], full, p);
          }
        }
      }
      if (full === 0) break;
    }
    results.push({a: support, n, min: minimum, wit: witnesses, points: endpoints});
  }
  return results;
}

function policySummary(rows, mask) {
  const vertices = rows.map((_, i) => i).filter(i => (mask >> i) & 1);
  const forms = new Map();
  let policies = 0;
  let constantZero = 0;
  for (const p of vertices) {
    const available = mask ^ (1 << p);
    for (let full = available; ; full = (full - 1) & available) {
      const neighbors = rows[p] & full;
      const inNeighbor = i => (neighbors >> i) & 1;
      const inFull = i => (full >> i) & 1;
      // Coefficients of twice the homogeneous extension to the positive cone.
      const coefficients = vertices.map(i => -inNeighbor(i));
      for (let k = 0; k < vertices.length; k++) {
        for (let l = k + 1; l < vertices.length; l++) {
          const i = vertices[k], j = vertices[l];
          const edge = (rows[i] >> j) & 1;
          coefficients.push(2 * inFull(i) * inFull(j) * edge
            + (1 - 2 * inFull(i)) * inNeighbor(j)
            + (1 - 2 * inFull(j)) * inNeighbor(i));
        }
      }
      policies++;
      if (coefficients.some(Boolean)) {
        const key = String.fromCharCode(...coefficients.map(c => c + 70));
        forms.set(key, neighbors !== 0);
      } else {
        constantZero++;
      }
      if (full === 0) break;
    }
  }
  const neighborCount = [...forms.values()].filter(Boolean).length;
  return {
    mask, vertices: vertices.length, policies, constantZero,
    distinct_nonconstant: forms.size,
    neighbor_restriction: neighborCount,
    edge_restriction: forms.size - neighborCount
  };
}

function replay(rows, residual) {
  const size = 2 ** rows.length;
  const data = exactUniform(rows);
  const residualMasks = new Set(residual.maps.map(x => x.support));
  const edges = Array.from({length: size}, (_, m) =>
    rows.reduce((sum, row, i) => sum + ((m >> i) & 1) * countBits(m & row), 0) / 2);
  const independentMinimum = new Array(size).fill(Infinity);

  for (let n = 1; n <= rows.length; n++) {
    const k = Math.ceil(n / 2);
    const best = new Array(size).fill(Infinity);
    for (let m = 1; m < size; m++) {
      if (countBits(m) !== k) continue;
      const maxDegree = Math.max(...rows.map((row, i) =>
        ((m >> i) & 1) ? countBits(m & row) : 0));
      best[m] = 2 * edges[m] - (n % 2) * maxDegree;
    }
    // A subset-minimum transform independently extends the k-set costs.
    for (let i = 0; i < rows.length; i++) {
      for (let m = 0; m < size; m++) {
        if ((m >> i) & 1) best[m] = Math.min(best[m], best[m ^ (1 << i)]);
      }
    }
    for (let m = 1; m < size; m++) {
      if (countBits(m) === n) independentMinimum[m] = best[m];
    }
  }

  const all = {}, remaining = {}, ties = [];
  for (const q of data) {
    if (q.min !== independentMinimum[q.a]) throw Error('Edge-deletion replay disagrees');
    if (50 * q.min > 2 * q.n ** 2) throw Error('Uniform violation');
    if (50 * q.min === 2 * q.n ** 2) ties.push(q.a);
    const tables = residualMasks.has(q.a) ? [all, remaining] : [all];
    for (const table of tables) {
      const counts = table[q.n] ??= {};
      counts[q.min] = (counts[q.min] ?? 0) + 1;
    }
  }
  if (ties.length !== 66 || !ties.every(m => countBits(m) === 5 &&
      rows.every((r, i) => !((m >> i) & 1) || countBits(r & m) === 2))) {
    throw Error('Induced five-cycle equality');
  }
  if (data.some(q => !ties.includes(q.a) && 169 * q.min > 6 * q.n ** 2)) {
    throw Error('Uniform gap');
  }
  if (data.some(q => residualMasks.has(q.a) && q.n < 13 && 72 * q.min > 2 * q.n ** 2)) {
    throw Error('Proper residual gap');
  }
  return {
    uniform_denominator: '2*n^2', nonempty_original_supports: data.length,
    endpoint_checks: data.reduce((n, q) => n + q.points, 0),
    uniform_numerator_distribution: all, residual_numerator_distribution: remaining,
    equality_masks: ties,
    templates: residual.templates.map(m => {
      const q = data[m - 1];
      return {...policySummary(rows, m), uniform_value_numerator: q.min,
        uniform_minimizers: q.wit.length, one_uniform_endpoint: q.wit[0]};
    })
  };
}

const read=n=>readFileSync(new URL(n,import.meta.url),'utf8');
const digest=x=>createHash('sha256').update(x).digest('hex');
const source=read('../../../c00-sharpness/C00PrimitiveGuard.lean'), raw=read('six-positive-templates.json');
if(digest(source)!=='680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b'||digest(raw)!=='aef2a43e97b270eb444249b27778abcf1e142812c03dc41b444f74a767cf199d')throw Error('Changed original graph or face family');
const rows=[...source.match(/def rowMask[\\s\\S]*?\\| _ => 0/)[0].matchAll(/\\| \\d+ => (\\d+)/g)].map(m=>Number(m[1]));
const result=replay(rows,JSON.parse(raw));
if(JSON.stringify(result)!==JSON.stringify(JSON.parse(read('critical-and-uniform-verdict.json'))))throw Error('Recorded output disagreement');
console.log(JSON.stringify(result,null,2));
