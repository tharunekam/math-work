function auditOrders(maximumOrder) {
  const records = [];
  for (let size = 2; size <= maximumOrder; size += 1) {
    const last = size - 1;
    const universe = (1 << size) - 1;
    const pop = new Uint8Array(universe + 1);
    for (let mask = 1; mask <= universe; mask += 1) pop[mask] = pop[mask >> 1] + (mask & 1);
    const edges = [];
    for (let left = 0; left < size; left += 1) {
      for (let right = left + 1; right < size; right += 1) edges.push([left, right]);
    }
    const count = 2 ** edges.length;
    const red = new Int32Array(size);
    const blue = new Int32Array(size);
    const degree = new Int32Array(size);
    const mixed = Array.from({ length: size }, () => new Int32Array(size));
    const result = { size, colorings: count, vertex_certificates: 0,
      nontrivial_sharp_density: 0, nontrivial_sharp_masks: [],
      sparse_nonmonochromatic_above_four: 0, every_vertex_strictly_one_majority_above_four: 0,
      exact_four_with_neutral_vertex: 0 };
    for (let step = 0; step < count; step += 1) {
      if (step > 0) {
        const changed = 31 - Math.clz32(step & -step);
        const [left, right] = edges[changed];
        red[left] ^= 1 << right;
        red[right] ^= 1 << left;
      }
      let degreeSum = 0;
      for (let vertex = 0; vertex < size; vertex += 1) {
        degree[vertex] = pop[red[vertex]];
        degreeSum += degree[vertex];
        blue[vertex] = universe ^ red[vertex] ^ (1 << vertex);
      }
      let cap = 0;
      for (let v = 0; v < size; v += 1) {
        for (let i = 0; i < size; i += 1) {
          mixed[v][i] = pop[red[v] & blue[i]];
          cap = Math.max(cap, mixed[v][i]);
        }
      }
      let allRed = true;
      let allBlue = true;
      let neutral = false;
      let sumVariation = 0;
      let sumProducts = 0;
      let weightedMixedEdges = 0;
      let totalDeficit = 0;
      for (let v = 0; v < size; v += 1) {
        let cut = 0;
        for (let i = 0; i < size; i += 1) {
          if (mixed[v][i] - mixed[i][v] !== degree[v] - degree[i]) throw new Error('reversal');
          sumVariation += Math.abs(degree[v] - degree[i]);
          weightedMixedEdges += (1 + degree[v] + last - degree[i]) * mixed[v][i];
          if (v === i) continue;
          totalDeficit += cap - mixed[v][i];
          cut += (red[v] & (1 << i)) !== 0 ? mixed[i][v] : mixed[v][i];
        }
        const product = degree[v] * (last - degree[v]);
        if (cut !== product || product > last * cap) throw new Error('anchored cut');
        allRed = allRed && 2 * degree[v] > last;
        allBlue = allBlue && 2 * degree[v] < last;
        neutral = neutral || 2 * degree[v] === last;
        sumProducts += product;
        result.vertex_certificates += 1;
      }
      if (2 * totalDeficit < sumVariation || totalDeficit + sumProducts !== size * last * cap) {
        throw new Error('total degree variation');
      }
      const left = degreeSum * (size * last - degreeSum);
      const right = size * size * last * cap;
      if (left !== weightedMixedEdges) throw new Error('weighted mixed identity');
      if (left > right) throw new Error('density product');
      if (left === right && left > 0) {
        result.nontrivial_sharp_density += 1;
        if (result.nontrivial_sharp_masks.length < 8) result.nontrivial_sharp_masks.push(step ^ (step >> 1));
      }
      if (last > 4 * cap) {
        if (!(allRed || allBlue)) throw new Error('unanimity');
        result.every_vertex_strictly_one_majority_above_four += 1;
        if (degreeSum > 0 && degreeSum < size * last) result.sparse_nonmonochromatic_above_four += 1;
      }
      if (last === 4 * cap && neutral) result.exact_four_with_neutral_vertex += 1;
    }
    records.push(result);
  }
  return records;
}

const maximumOrder = Number(process.argv[2] || 7);
if (!Number.isInteger(maximumOrder) || maximumOrder < 2 || maximumOrder > 7) throw new Error('Expected an order from 2 to 7');
console.log(JSON.stringify(auditOrders(maximumOrder), null, 2));
