/** Binary subset closure from the original physical progression constraints. */
export function generate(width = 23) {
  if (width !== 23) throw Error("The registered score and derivative cover width 23");
  const size = 2 ** width;
  const full = (1n << BigInt(size)) - 1n;
  const columns = [];
  for (let site = 0; site < width; site++) {
    const span = 2 ** site;
    let plane = ((1n << BigInt(span)) - 1n) << BigInt(span);
    for (let length = 2*span; length < size; length *= 2) plane |= plane << BigInt(length);
    columns.push(plane);
  }
  let blocked = 0n;
  for (let step = 1; 3*step < width; step++) {
    for (let start = 0; start+3*step < width; start++) {
      blocked |= columns[start] & columns[start+step] & columns[start+2*step] & columns[start+3*step];
    }
  }
  const free = full ^ blocked;
  const population = [];
  for (const plane of columns) {
    let carry = plane;
    for (let bit = 0; carry; bit++) {
      const old = population[bit] ?? 0n;
      population[bit] = old ^ carry;
      carry &= old;
    }
  }
  const score = [0n, 0n, 0n, 0n];
  for (let rank = 1; rank <= 14; rank++) {
    let plane = free;
    for (let bit = 0; bit < population.length; bit++) {
      plane &= (rank >>> bit) & 1 ? population[bit] : full ^ population[bit];
    }
    for (let site = 0; site < width; site++) plane |= (plane << BigInt(2**site)) & columns[site];
    for (let bit = 0; bit < 4; bit++) {
      score[bit] = (rank >>> bit) & 1 ? score[bit] | plane : score[bit] ^ (score[bit] & plane);
    }
  }
  const cap = new Uint8Array(size);
  const mandatory = new Uint32Array(size);
  function unpack(plane, flag, output) {
    const hex = plane.toString(16);
    for (let n = 0; n < hex.length; n++) {
      const code = hex.charCodeAt(hex.length - 1 - n);
      const digit = code > 64 ? code - 87 : code - 48;
      if (digit & 1) output[4*n] |= flag;
      if (digit & 2) output[4*n+1] |= flag;
      if (digit & 4) output[4*n+2] |= flag;
      if (digit & 8) output[4*n+3] |= flag;
    }
  }
  for (let bit = 0; bit < 4; bit++) unpack(score[bit], 1 << bit, cap);
  for (let site = 0; site < width; site++) {
    const flag = 1 << site;
    const plane = columns[site] & (score[0] ^ (score[0] << BigInt(flag)));
    unpack(plane, flag, mandatory);
  }
  let deleted = 0, marked = 0;
  for (let w = 0; w < size; w++) {
    let remaining = w, expected = 0;
    while (remaining) {
      const bit = remaining & -remaining;
      remaining ^= bit;
      const change = cap[w] - cap[w ^ bit];
      if (change !== 0 && change !== 1) throw Error("Nonunit capacity deletion at "+w);
      if (change) {expected |= bit; marked++;}
      deleted++;
    }
    if (expected !== mandatory[w]) throw Error("Invalid mandatory mask at "+w);
  }
  if (deleted !== 96468992 || marked !== 57098466) throw Error("Unexpected physical derivatives");
  return {cap, mandatory, deleted, marked};
}
