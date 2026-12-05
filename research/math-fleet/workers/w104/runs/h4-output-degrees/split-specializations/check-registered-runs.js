'use strict';

// Every nonzero derivative direction of a power map is an invertible rescaling of direction 1.
function fieldTables(n) {
  const size = 2 ** n;
  const order = size - 1;
  const exp = new Uint32Array(order);
  const log = new Uint32Array(size);
  for (let modulus = size + 1; modulus < 2 * size; modulus += 2) {
    let x = 1;
    for (let i = 0; i < order; i++) {
      exp[i] = x;
      log[x] = i;
      const shifted = 2 * x;
      x = shifted >= size ? shifted ^ modulus : shifted;
      if (x === 1) {
        if (i === order - 1) return {size, order, modulus, exp, log};
        break;
      }
    }
  }
  throw Error('No primitive binary polynomial found');
}

function inverse(d, order) {
  let [r, s] = [order, d];
  let [a, b] = [0, 1];
  while (s !== 0) {
    const quotient = Math.floor(r / s);
    [r, s] = [s, r - quotient * s];
    [a, b] = [b, a - quotient * b];
  }
  return r === 1 ? (a + order) % order : 0;
}

function audit(n) {
  const {size, order, modulus, exp, log} = fieldTables(n);
  const cached = new Map();
  const powers = new Uint32Array(size);
  const counts = new Uint32Array(size);
  function uniformity(d) {
    if (cached.has(d)) return cached.get(d);
    for (let x = 1; x < size; x++) powers[x] = exp[(log[x] * d) % order];
    counts.fill(0);
    let largest = 0;
    for (let x = 0; x < size; x += 2) {
      const y = powers[x] ^ powers[x + 1];
      counts[y] += 2;
      largest = Math.max(largest, counts[y]);
    }
    cached.set(d, largest);
    return largest;
  }
  let relations = 0;
  const registered = new Set();
  for (let k = 1; k < n; k++) {
    const run = 2 ** k - 1;
    const reciprocal = inverse(run, order);
    for (const seed of reciprocal ? [run, reciprocal] : [run]) {
      let d = seed;
      for (let j = 0; j < n; j++) {
        const admissible = inverse(d, order) !== 0 && uniformity(d) === 4;
        if (admissible !== (k + 1 === n)) {
          throw Error(JSON.stringify({n, k, d, j, admissible}));
        }
        if (k >= 3 && k + 2 <= n && uniformity(d) < 6) {
          throw Error(JSON.stringify({n, k, d, j, missing: 'six-input fibre'}));
        }
        if (admissible) registered.add(d);
        d = (2 * d) % order;
        relations++;
      }
    }
  }
  return {dimension: n, primitive_modulus: modulus, rotated_or_inverse_relations: relations,
    directly_computed_uniformities: cached.size, registered_exponents: registered.size};
}

console.log(JSON.stringify([2, 4, 6, 8, 10, 12, 14, 16].map(audit), null, 2));
