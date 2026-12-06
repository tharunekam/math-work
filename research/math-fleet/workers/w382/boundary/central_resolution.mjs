/** Encode and refute fixed physical obstructions at the center of an interval of length 90. */
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';

function coreFormula(edges, width = 45, threshold = 20) {
  const rows = [];
  const counter = Array.from({length: width + 1}, () => []);
  let variables = width;

  function cutoff(length, population) {
    if (population === 0) return true;
    if (population > length) return false;
    return counter[length][population];
  }

  function emit(literals) {
    const clause = [];
    for (const [wire, positive] of literals) {
      if (typeof wire === 'boolean') {
        if (wire === positive) return;
      } else {
        clause.push(positive ? wire : -wire);
      }
    }
    rows.push(clause);
  }

  for (let step = 1; 3 * step < width; step++) {
    for (let start = 0; start + 3 * step < width; start++) {
      rows.push([0, 1, 2, 3].map(j => -(start + j * step + 1)));
    }
  }
  for (let i = 0; i < width; i++) {
    for (let j = 0; j < Math.min(i + 1, threshold); j++) {
      const point = i + 1;
      const output = ++variables;
      counter[i + 1][j + 1] = output;
      const prior = cutoff(i, j + 1);
      const lower = cutoff(i, j);
      emit([[prior, false], [output, true]]);
      emit([[lower, false], [point, false], [output, true]]);
      emit([[output, false], [prior, true], [lower, true]]);
      emit([[output, false], [prior, true], [point, true]]);
    }
  }
  rows.push([cutoff(width, threshold)]);
  for (const {mask} of edges) {
    const clause = [];
    for (let j = 0; j < width; j++) {
      if ((BigInt(mask) >> BigInt(j)) & 1n) clause.push(-j - 1);
    }
    rows.push(clause);
  }
  return {variables, rows};
}

/** Return ordinary resolution parents. The independent checker never relies on search state. */
function resolutionSearch(formula, limit = 200000) {
  const {variables, rows} = formula;
  const clauses = [];
  const parents = [];
  const watches = Array.from({length: 2 * variables + 2}, () => []);
  const trail = [];
  const boundaries = [];
  const value = new Int8Array(variables + 1);
  const level = new Int32Array(variables + 1);
  const reason = new Int32Array(variables + 1);
  const activity = new Float64Array(variables + 1);
  const phase = new Int8Array(variables + 1).fill(-1);
  let cursor = 0;
  let increment = 1;
  let restarts = 0;
  let decisions = 0;
  let conflicts = 0;
  let nextRestart = 128;

  function watchKey(literal) {
    return literal > 0 ? 2 * literal : -2 * literal + 1;
  }
  function assigned(literal) {
    return literal > 0 ? value[literal] : -value[-literal];
  }
  function assign(literal, cause) {
    const variable = Math.abs(literal);
    const sign = literal > 0 ? 1 : -1;
    if (value[variable]) return value[variable] === sign;
    value[variable] = phase[variable] = sign;
    level[variable] = boundaries.length;
    reason[variable] = cause;
    trail.push(literal);
    return true;
  }
  function add(clause, derivation) {
    const id = clauses.length;
    clauses.push(clause.slice());
    if (derivation) parents.push(derivation);
    if (clause.length >= 2) {
      watches[watchKey(clause[0])].push(id);
      watches[watchKey(clause[1])].push(id);
    }
    return id;
  }

  for (const row of rows) {
    const id = add(row, null);
    if (row.length === 1 && !assign(row[0], id)) throw Error('Contradictory original units');
    for (const literal of row) activity[Math.abs(literal)] += 0.00001;
  }

  function propagate() {
    while (cursor < trail.length) {
      const falseLiteral = -trail[cursor++];
      const pending = watches[watchKey(falseLiteral)];
      for (let i = 0; i < pending.length;) {
        const id = pending[i];
        const clause = clauses[id];
        if (clause[0] === falseLiteral) {
          clause[0] = clause[1];
          clause[1] = falseLiteral;
        }
        if (clause[1] !== falseLiteral) throw Error('Invalid watched literal');
        if (assigned(clause[0]) === 1) {
          i++;
          continue;
        }
        let replacement = 2;
        while (replacement < clause.length && assigned(clause[replacement]) === -1) replacement++;
        if (replacement < clause.length) {
          clause[1] = clause[replacement];
          clause[replacement] = falseLiteral;
          watches[watchKey(clause[1])].push(id);
          pending[i] = pending[pending.length - 1];
          pending.pop();
          continue;
        }
        if (assigned(clause[0]) === -1) return id;
        if (!assign(clause[0], id)) throw Error('Inconsistent propagation');
        i++;
      }
    }
    return -1;
  }

  function backtrack(to) {
    if (boundaries.length <= to) return;
    const stop = boundaries[to];
    for (let i = trail.length - 1; i >= stop; i--) value[Math.abs(trail[i])] = 0;
    trail.length = cursor = stop;
    boundaries.length = to;
  }

  function keepAncestors(last) {
    const base = rows.length;
    const used = new Uint8Array(parents.length);
    used[last - base] = 1;
    for (let i = parents.length - 1; i >= 0; i--) {
      if (used[i]) {
        for (const parent of parents[i]) if (parent >= base) used[parent - base] = 1;
      }
    }
    const chains = [];
    const remapped = new Int32Array(used.length);
    for (let i = 0; i < used.length; i++) {
      if (!used[i]) continue;
      remapped[i] = base + chains.length;
      chains.push(parents[i].map(parent => parent < base ? parent : remapped[parent - base]));
    }
    return {chains, decisions, conflicts, restarts};
  }

  while (conflicts < limit) {
    const conflict = propagate();
    if (conflict < 0) {
      let variable = 0;
      for (let i = 1; i <= variables; i++) {
        if (!value[i] && (!variable || activity[i] > activity[variable])) variable = i;
      }
      if (!variable) return {sat: true, model: Array.from(value), conflicts};
      boundaries.push(trail.length);
      decisions++;
      assign(phase[variable] * variable, -1);
      continue;
    }

    conflicts++;
    const current = boundaries.length;
    const learned = new Set(clauses[conflict]);
    const chain = [conflict];
    let remaining = 0;
    for (const literal of learned) if (level[Math.abs(literal)] === current) remaining++;
    let position = trail.length;
    while (remaining > (current === 0 ? 0 : 1)) {
      let pivot;
      do {
        if (!position) throw Error('Missing resolution pivot');
        pivot = trail[--position];
      } while (!learned.has(-pivot));
      const variable = Math.abs(pivot);
      const cause = reason[variable];
      if (cause < 0 || level[variable] !== current) throw Error('Unjustified resolution pivot');
      learned.delete(-pivot);
      remaining--;
      chain.push(cause);
      activity[variable] += increment;
      for (const literal of clauses[cause]) {
        if (literal === pivot || learned.has(literal)) continue;
        if (learned.has(-literal)) throw Error('Tautological resolvent');
        learned.add(literal);
        if (level[Math.abs(literal)] === current) remaining++;
      }
    }
    if (current === 0) {
      if (learned.size) throw Error('Nonempty root clause');
      return keepAncestors(add([], chain));
    }

    const row = [...learned].sort((a, b) => level[Math.abs(b)] - level[Math.abs(a)]);
    if (level[Math.abs(row[0])] !== current) throw Error('Clause is not asserting');
    for (const literal of row) activity[Math.abs(literal)] += increment;
    increment /= 0.95;
    if (increment > 1e75) {
      for (let i = 1; i <= variables; i++) activity[i] *= 1e-75;
      increment *= 1e-75;
    }
    backtrack(row.length >= 2 ? level[Math.abs(row[1])] : 0);
    if (!assign(row[0], add(row, chain))) throw Error('Inconsistent learned assignment');
    if (conflicts === nextRestart) {
      backtrack(0);
      restarts++;
      nextRestart += Math.min(1024, 128 + restarts * 16);
    }
  }
  return {limit, conflicts, decisions, restarts};
}

function validatePhysicalEdges(core, edges) {
  const supports = new Set();
  for (const {mask, a, d} of edges) {
    if (a < 0 || a >= 45 || d <= 0 || a + 3 * d < 45 || a + 3 * d >= 90) {
      throw Error('Invalid crossing progression');
    }
    let left = 0n;
    for (let j = 0; j < 4; j++) {
      const p = a + j * d;
      if (p < 45) left |= 1n << BigInt(p);
      else if (!(BigInt(core) & (1n << BigInt(p - 45)))) throw Error('Unsupported right site');
    }
    if (left !== BigInt(mask) || supports.has(mask)) throw Error('Invalid left support');
    supports.add(mask);
  }

}

function validateResolution(formula, chains) {
  const values = formula.rows.map(row => {
    let positive = 0n;
    let negative = 0n;
    for (const literal of row) {
      const bit = 1n << BigInt(Math.abs(literal) - 1);
      if (literal > 0) positive |= bit;
      else negative |= bit;
    }
    return [positive, negative];
  });
  let resolutions = 0;
  let longest = 0;
  for (const chain of chains) {
    if (!chain.length || !chain.every(i => Number.isInteger(i) && i >= 0 && i < values.length)) {
      throw Error('Invalid resolution parents');
    }
    let [positive, negative] = values[chain[0]];
    for (let j = 1; j < chain.length; j++) {
      const [otherPositive, otherNegative] = values[chain[j]];
      const forward = positive & otherNegative;
      const backward = negative & otherPositive;
      if ((forward !== 0n) === (backward !== 0n)) throw Error('Missing or ambiguous pivot');
      const pivot = forward | backward;
      if (pivot & (pivot - 1n)) throw Error('Multiple pivots');
      positive = (positive | otherPositive) ^ pivot;
      negative = (negative | otherNegative) ^ pivot;
      if (positive & negative) throw Error('Tautological resolvent');
      resolutions++;
    }
    longest = Math.max(longest, chain.length);
    values.push([positive, negative]);
  }
  if (!chains.length || values.at(-1).some(x => x !== 0n)) throw Error('Nonempty final clause');
  return {variables: formula.variables, inputs: formula.rows.length, derived: chains.length,
    resolutions, longest_chain: longest, final_clause: []};
}

function validateCoreResolution(core, edges, chains) {
  validatePhysicalEdges(core, edges);
  return validateResolution(coreFormula(edges), chains);
}
function packCoreChains(chains) {
  const bytes = [];
  function put(value) {
    do {
      const low = value % 128;
      value = Math.floor(value / 128);
      bytes.push(low + (value ? 128 : 0));
    } while (value);
  }
  for (const chain of chains) {
    put(chain.length);
    chain.forEach(put);
  }
  return Uint8Array.from(bytes);
}

function unpackCoreChains(bytes) {
  let position = 0;
  function read() {
    let value = 0;
    let scale = 1;
    while (position < bytes.length && scale <= 2 ** 42) {
      const digit = bytes[position++];
      value += (digit & 127) * scale;
      if (digit < 128) {
        if (!digit && scale > 1) throw Error('Nonminimal integer encoding');
        return value;
      }
      scale *= 128;
    }
    throw Error('Invalid resolution integer');
  }
  const chains = [];
  while (position < bytes.length) {
    const size = read();
    if (!size || size > bytes.length - position) throw Error('Invalid chain length');
    const chain = [];
    for (let i = 0; i < size; i++) chain.push(read());
    chains.push(chain);
  }
  return chains;
}


export {coreFormula, resolutionSearch, validatePhysicalEdges, validateResolution,
  validateCoreResolution, packCoreChains, unpackCoreChains};

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const directory = new URL('matrix/central-compatibility/resolution/', import.meta.url);
  const core = Number(process.argv[2]);
  assert(Number.isInteger(core) && core >= 0 && core < 4096);
  const info = JSON.parse(readFileSync(new URL(core + '.json', directory)));
  const data = Buffer.concat(info.parts.map(name => {
    const contents = readFileSync(new URL(name, directory));
    return name.endsWith('.b64') ? Buffer.from(contents.toString('ascii').trim(), 'base64') : contents;
  }));
  assert.equal(data.length, info.bytes);
  assert.equal(createHash('sha256').update(data).digest('hex'), info.sha256);
  const result = validateCoreResolution(core, info.edges, unpackCoreChains(data));
  for (const [name, value] of Object.entries(result)) assert.deepEqual(info[name], value);
  if (process.argv.includes('--regenerate')) {
    const search = resolutionSearch(coreFormula(info.edges));
    assert.deepEqual(Buffer.from(packCoreChains(search.chains)), data);
  }
  console.log(JSON.stringify({core, ...result}));
}
