'use strict';

// Row k has weight k+1. Its signed digit rule is
// a_s(base*n+j) = weight * a_next(n).
function validate(base, rows) {
  if (!Number.isSafeInteger(base) || base < 2 || !Array.isArray(rows) || !rows.length)
    throw Error('expected an integer base >= 2 and at least one row');
  const sign = value => value === -1 || value === 1;
  for (const row of rows) {
    const validState = s => Number.isSafeInteger(s) && s >= 0 && s < row.terminal.length;
    if (!Array.isArray(row.terminal) || !row.terminal.every(sign) ||
        !validState(row.start) || row.terminal[row.start] !== 1 ||
        row.digits.length !== row.terminal.length) throw Error('row data');
    for (let s = 0; s < row.digits.length; ++s) {
      const actions = row.digits[s];
      if (actions.length !== base ||
          actions.some(([next, weight]) => !validState(next) || !sign(weight)))
        throw Error('digit action');
      const [next, weight] = actions[0];
      if (row.terminal[s] !== weight * row.terminal[next]) throw Error('padding zero');
    }
  }
}

function gcd(a, b) {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b) [a, b] = [b, a % b];
  return a;
}
const zero = n => Array(n).fill(0n);
const dot = (a, b) => a.reduce((total, x, i) => total + x * b[i], 0n);
const action = (matrix, column) => matrix.map(row => dot(row, column));
function rightAction(row, matrix) {
  const answer = zero(row.length);
  for (let i = 0; i < row.length; ++i) {
    if (row[i] === 0n) continue;
    for (let j = 0; j < row.length; ++j) answer[j] += row[i] * matrix[i][j];
  }
  return answer;
}

// Exact membership in a rational vector space with integer generators.
// Each echelon row vanishes at the pivot of every previously inserted row.
class Span {
  constructor() { this.rows = []; }
  remainder(input) {
    let v = input.slice();
    for (const { p, row } of this.rows) {
      if (v[p] === 0n) continue;
      const multiple = v[p];
      v = v.map((x, j) => row[p] * x - multiple * row[j]);
      const common = v.reduce(gcd, 0n);
      if (common > 1n) v = v.map(x => x / common);
    }
    return v;
  }
  add(input) {
    const row = this.remainder(input);
    const p = row.findIndex(x => x !== 0n);
    if (p < 0) return false;
    this.rows.push({p, row});
    return true;
  }
  contains(input) { return this.remainder(input).every(x => x === 0n); }
}

function representation(base, rows) {
  validate(base, rows);
  const weightSum = rows.length * (rows.length + 1) / 2;
  const joint = [rows.map(row => row.start)];
  const index = new Map([[joint[0].join(','), 0]]);
  const transitions = [];
  for (let i = 0; i < joint.length; ++i) {
    const outcomes = [];
    function digits(k, degree, sign, next) {
      if (k === rows.length) {
        const key = next.join(',');
        if (!index.has(key)) { index.set(key, joint.length); joint.push(next.slice()); }
        outcomes.push([degree, sign, index.get(key)]);
        return;
      }
      for (let d = 0; d < base; ++d) {
        const [q, w] = rows[k].digits[joint[i][k]][d];
        next.push(q);
        digits(k + 1, degree + (k + 1) * d, sign * BigInt(w), next);
        next.pop();
      }
    }
    digits(0, 0, 1n, []);
    transitions.push(outcomes);
  }
  const dim = joint.length * weightSum;
  const mat = Array.from({length: base}, () => Array.from({length: dim}, () => zero(dim)));
  const initial = zero(dim);
  for (let s = 0; s < joint.length; ++s) {
    initial[s * weightSum] = joint[s].reduce((v, q, k) => v * BigInt(rows[k].terminal[q]), 1n);
    for (let c = 0; c < weightSum; ++c) {
      for (const [deg, sign, q] of transitions[s]) {
        const j = (c + deg) % base;
        const carry = (c + deg - j) / base;
        mat[j][s * weightSum + c][q * weightSum + carry] += sign;
      }
    }
  }
  return {mat, initial, joint: joint.length, dim};
}

function atIndex(mat, initial, base, n) {
  let x = initial;
  const digits = [];
  for (; n > 0n; n /= BigInt(base)) digits.push(Number(n % BigInt(base)));
  for (const d of digits.reverse()) x = action(mat[d], x);
  return x;
}

function decide(base, rows) {
  const {mat, initial, dim, joint} = representation(base, rows);
  const e = zero(dim); e[0] = 1n;
  const observable = new Span();
  observable.add(e);
  const basis = [{row: e, suffix: []}];
  for (let i = 0; i < basis.length; ++i) {
    for (let d = 0; d < base; ++d) {
      const row = rightAction(basis[i].row, mat[d]);
      if (observable.add(row)) basis.push({row, suffix: [d, ...basis[i].suffix]});
    }
  }
  const states = [], ids = new Map();
  function identify(vector, n) {
    const values = basis.map(e => dot(e.row, vector));
    for (let k = 0; k < values.length; ++k) {
      if (values[k] < -1n || values[k] > 1n) {
        const degree = basis[k].suffix.reduce((a,d) => BigInt(base)*a + BigInt(d), n);
        return { flat: false, degree: String(degree), coefficient: String(values[k]) };
      }
    }
    const key = values.join(',');
    if (!ids.has(key)) {
      ids.set(key, states.length);
      states.push({vector, n, next: []});
    }
    return ids.get(key);
  }
  // A violation may already occur in the initial observable tuple.
  const start = identify(initial, 0n);
  if (typeof start !== 'number') return {...start, joint, dim, rank: basis.length};
  for (let i = 0; i < states.length; ++i) {
    const {vector, n, next} = states[i];
    for (let d = 0; d < base; ++d) {
      const child = identify(action(mat[d], vector), BigInt(base)*n + BigInt(d));
      if (typeof child !== 'number') return {...child, joint, dim, rank: basis.length};
      next.push(child);
    }
  }
  // Differences of representatives generate an invariant space of invisible errors.
  const kernel = new Span(), seeds = [];
  function add(x) { if (kernel.add(x)) seeds.push(x); }
  for (const st of states) {
    for (let d = 0; d < base; ++d) {
      const v = action(mat[d], st.vector), w = states[st.next[d]].vector;
      add(v.map((x,j) => x - w[j]));
    }
  }
  for (let i = 0; i < seeds.length; ++i)
    for (const m of mat) add(action(m, seeds[i]));
  return {flat:true, joint, dim, rank:basis.length,
    states: states.map(st => ({n:String(st.n), coeff:Number(st.vector[0]), next:st.next})),
    nullRows: kernel.rows.map(e => e.row.map(String))};
}

// Verifies the invariant straight from the certificate. No observable-space
// calculation, graph discovery or coefficients-at-a-finite-cutoff assumption.
function verify(base, rows, cert) {
  const {mat, initial, dim} = representation(base, rows);
  if (!cert.flat) {
    const v = atIndex(mat, initial, base, BigInt(cert.degree));
    return String(v[0]) === cert.coefficient && (v[0] < -1n || v[0] > 1n);
  }
  const invisible = new Span();
  const generators = cert.nullRows.map(row => row.map(BigInt));
  for (const v of generators) {
    if (v.length !== dim || v[0] !== 0n) return false;
    invisible.add(v);
  }
  for (const v of generators)
    for (const t of mat) if (!invisible.contains(action(t, v))) return false;
  if (!cert.states.length || cert.states[0].n !== '0') return false;
  const reps = cert.states.map(st => atIndex(mat, initial, base, BigInt(st.n)));
  for (let i = 0; i < reps.length; ++i) {
    const st = cert.states[i];
    if (![-1,0,1].includes(st.coeff) || reps[i][0] !== BigInt(st.coeff) ||
        st.next.length !== base) return false;
    for (let d = 0; d < base; ++d) {
      if (!Number.isSafeInteger(st.next[d]) || st.next[d] < 0 || st.next[d] >= reps.length)
        return false;
      const v = action(mat[d], reps[i]), w = reps[st.next[d]];
      if (!invisible.contains(v.map((x,j) => x-w[j]))) return false;
    }
  }
  return true;
}

function calibration() {
  const plus = {start:0, terminal:[1], digits:[[[0,1],[0,1]]]};
  const alternating = {start:0, terminal:[1,1], digits:[[[1,1],[1,-1]],[[1,1],[1,1]]]};
  const four = [plus, alternating, alternating, alternating];
  const nine = Array(9).fill(plus);
  const results = [four, nine].map(rows => {
    const certificate = decide(2, rows);
    if (!verify(2, rows, certificate)) throw Error('verification failed');
    return {base:2, rows, certificate};
  });
  return results;
}
module.exports = {representation, decide, verify, calibration};
if (require.main === module) console.log(JSON.stringify(calibration(), null, 2));
