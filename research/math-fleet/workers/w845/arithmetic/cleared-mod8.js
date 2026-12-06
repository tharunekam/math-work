"use strict";

const {makeCircuit, decodeRows, exactProduct} = require("./global-coefficient-sat");

// For each dense sign row F_k, write (1-x^k) F_k = 1 - 2 T_k.
// The coefficient of T_k at k*j is b_(k,j) - b_(k,j-1), where b
// indicates a negative sign. This clears all nine geometric denominators.
// Modulo eight the product retains only the single and double T terms.
function makeClearedMod8(Solver, horizon, options = {}) {
  if (!Number.isSafeInteger(horizon) || horizon < 1) throw Error("positive horizon required");
  const fixed = options.fixedThrough === undefined ? -1 : options.fixedThrough;
  if (!Number.isSafeInteger(fixed) || fixed < -1) throw Error("invalid frozen degree");
  const frozen = options.rows === undefined ? undefined : decodeRows(options.rows);
  const solver = new Solver();
  const circuit = makeCircuit(solver);
  const {truth} = circuit;
  const negative = [], free = [];
  for (let k = 1; k <= 9; k++) {
    const row = [-truth];
    for (let j = 1; j*k <= horizon; j++) {
      if (j*k <= fixed) {
        const sign = frozen?.[k-1]?.[j];
        if (sign !== 1 && sign !== -1) throw Error("frozen signing incomplete");
        if (k === 1 && j === 1 && sign !== 1) throw Error("frozen prefix is not normalized");
        row.push(sign === -1 ? truth : -truth);
      } else if (k === 1 && j === 1) {
        row.push(-truth);
      } else {
        const bit = circuit.variable();
        free.push(bit);
        row.push(bit);
      }
    }
    negative.push(row);
  }

  // D(x) is the ordinary integral denominator, through degree 45.
  let denominator = [1];
  for (let k = 1; k <= 9; k++) {
    const next = Array(denominator.length+k).fill(0);
    denominator.forEach((x,n) => {next[n] += x; next[n+k] -= x;});
    denominator = next;
  }
  const parity = Array(horizon+1).fill(0);
  parity[0] = 1;
  for (let k = 1; k <= 9; k++) {
    for (let n = k; n <= horizon; n++) parity[n] ^= parity[n-k];
  }
  // The candidate flat product has coefficients parity[n] - 2*output[n].
  const output = parity.map((value,n) => n > 0 && value ? circuit.variable() : -truth);
  const changes = negative.map(row => row.map((bit,j) =>
    j === 0 ? -truth : circuit.xor(bit,row[j-1])));
  const quadratic = Array.from({length:horizon+1},() => []);
  for (let k=1; k<=9; k++) {
    for (let l=k+1; l<=9; l++) {
      for (let i=1; k*i+l<=horizon; i++) {
        if (changes[k-1][i] === -truth) continue;
        for (let j=1; k*i+l*j<=horizon; j++) {
          const product = circuit.and(changes[k-1][i],changes[l-1][j]);
          if (product !== -truth) quadratic[k*i+l*j].push(product);
        }
      }
    }
  }

  function xorAll(bits) {
    let current = bits.slice();
    while (current.length > 1) {
      const next = [];
      for (let i=0; i<current.length; i+=2) {
        next.push(i+1 < current.length ? circuit.xor(current[i],current[i+1]) : current[i]);
      }
      current = next;
    }
    return current.length ? current[0] : -truth;
  }

  for (let n=0; n<=horizon; n++) {
    let doubledConstant = n === 0 ? -1 : 0;
    const summands = [];
    for (let d=0; d<denominator.length && d<=n; d++) {
      doubledConstant += denominator[d] * parity[n-d];
      if (denominator[d] && output[n-d] !== -truth) {
        summands.push([output[n-d],-denominator[d]]);
      }
    }
    if (doubledConstant % 2) throw Error("unsigned support identity violated");
    const constant = ((doubledConstant/2)%4+4)%4;
    let low = constant & 1 ? truth : -truth;
    const highBits = quadratic[n].slice();
    if (constant & 2) highBits.push(truth);
    for (let k=1; k<=9; k++) {
      if (n>0 && n%k===0) {
        const j=n/k;
        summands.push([negative[k-1][j],1],[negative[k-1][j-1],-1]);
      }
    }
    for (const [bit,weight] of summands) {
      const residue = ((weight%4)+4)%4;
      if (residue & 2) highBits.push(bit);
      if (residue & 1) {
        highBits.push(circuit.and(low,bit));
        low = circuit.xor(low,bit);
      }
    }
    circuit.clause([-low]);
    circuit.clause([-xorAll(highBits)]);
  }

  function readModel() {
    const model = solver.get_model();
    const bitValue = lit => lit>0 ? model[lit-1]===1 : model[-lit-1]===0;
    const rows = negative.map(row => row.map(bit => bitValue(bit) ? -1 : 1));
    const product = exactProduct(rows,horizon);
    let firstFailure = null;
    for (let n=0; n<=horizon; n++) {
      const flat = parity[n] - (bitValue(output[n]) ? 2 : 0);
      if ((product[n]-BigInt(flat))%8n !== 0n) throw Error("cleared model coefficient mismatch at "+n);
      if (firstFailure === null && (product[n] < -1n || product[n] > 1n)) firstFailure=n;
    }
    return {rows, coefficients:product.map(String), flat:firstFailure===null, first_failure:firstFailure};
  }
  return {solver, circuit, free, readModel, negative, output,
    metadata:{horizon, width:3, fixed_through:fixed, free_signs:free.length,
      output_signs:output.filter(x=>x!==-truth).length, ...circuit.counts}};
}

module.exports={makeClearedMod8};
