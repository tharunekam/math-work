// Direct singleton evolution and a separate scan of the necessary first-wrap gates.
// Run with Node.js. Low bits of each integer are the cells nearest the right edge.
function verify(rank = 17, frontWidth = 200) {
  const period = 2 ** rank;
  const mask = (1n << BigInt(frontWidth)) - 1n;
  function firstSet(value) {
    let j = 0;
    while (j < frontWidth && (value & 1n) === 0n) {
      value >>= 1n;
      j++;
    }
    return j;
  }

  let row = 1n;
  const rows = [];
  const records = new Array(rank + 1);
  for (let t = 0; t <= period + frontWidth; t++) {
    rows.push(row);
    if (t > 0 && t <= period && Number.isInteger(Math.log2(t))) {
      records[Math.log2(t)] = firstSet(row ^ 1n);
    }
    row = (row ^ ((row << 1n) | (row << 2n))) & mask;
  }
  if (records.some(j => j >= frontWidth)) throw Error('Record exceeds simulated width');

  const counts = new Array(rank + 1).fill(0);
  for (let t = 0; t < period; t++) {
    let n = t + 1;
    let power = 0;
    while (n % 2 === 0) {
      power++;
      n /= 2;
    }
    if (firstSet(rows[t] ^ mask) !== records[power]) {
      throw Error('Wrong right-edge black run at time ' + t);
    }
    counts[power]++;
  }

  let residueChecks = 0;
  for (let r = 0; r <= rank; r++) {
    const modulus = 2 ** r;
    for (let h = 1; h <= Math.min(modulus - 1, Math.floor(records[r] / 2)); h++) {
      const m = modulus - 1 - h;
      if (((rows[m + h] >> BigInt(2*h - 1)) & 1n) === 0n) {
        throw Error('A marked residue actually passes at rank ' + r);
      }
      residueChecks++;
    }
  }

  let screenSurvivors = 0;
  const passingPhases = [];
  for (let m = 0; m < period; m++) {
    let excluded = false;
    for (let r = 0; r <= rank; r++) {
      const modulus = 2 ** r;
      const h = modulus - 1 - m % modulus;
      if (h > 0 && 2*h <= records[r]) {
        excluded = true;
        break;
      }
    }
    if (!excluded) screenSurvivors++;
    let passes = true;
    for (let h = 1; 2*h <= records[rank]; h++) {
      if (((rows[m + h] >> BigInt(2*h - 1)) & 1n) !== 0n) {
        passes = false;
        break;
      }
    }
    if (passes && excluded) throw Error('Excluded phase passed the odd-track test');
    if (passes) passingPhases.push(m);
  }
  return {
    period, rank, front_width: frontWidth, records,
    edge_length_multiplicities: counts,
    checked_positive_single_rank_residues: residueChecks,
    combined_screen_surviving_phases: screenSurvivors,
    actual_passing_phases: passingPhases.length,
    actual_first_passes: passingPhases,
    scope: 'Exact integer evolution on the stated finite period',
  };
}

process.stdout.write(JSON.stringify(verify(), null, 2) + '\n');
