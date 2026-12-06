// Close the complete low-label square archive and the order-eleven raw boards
// under independently validated rectangle replacement rules. A low-byte lookup
// removes incompatible candidates before the full BigInt disjointness test.
export function closeInventoryMasks(baseMasks, recipeRows, track = false) {
  const rules = new Map();
  for (const [parent, hex] of recipeRows) {
    if (!rules.has(parent)) rules.set(parent, new Map());
    const set = rules.get(parent);
    if (!set.has(hex)) set.set(hex, BigInt("0x" + hex));
  }
  const indexed = [];
  for (const [parent, choices] of rules) {
    const masks = [...choices.values()];
    const rows = Array.from({length: 256}, (_, byte) =>
      masks.filter(x => !(Number(x & 255n) & byte)));
    indexed[parent] = {bit: 1n << BigInt(parent - 1), rows};
  }
  const known = new Set(baseMasks);
  let queue = [...known];
  const initial = known.size, added = [], parents = [], recipeMasks = [], rounds = [];
  while (queue.length) {
    let checked = 0, disjoint = 0;
    const next = [];
    for (const mask of queue) {
      const low = Number(mask & 255n);
      let blocks = mask, offset = 1;
      while (blocks) {
        let chunk = Number(blocks & 4294967295n) >>> 0;
        while (chunk) {
          const least = chunk & -chunk;
          const parent = offset + 31 - Math.clz32(least);
          chunk = (chunk ^ least) >>> 0;
          const index = indexed[parent];
          if (!index) continue;
          const rest = mask ^ index.bit;
          const byte = parent <= 8 ? low ^ (1 << (parent - 1)) : low;
          for (const child of index.rows[byte]) {
            checked++;
            if (rest & child) continue;
            disjoint++;
            const result = rest | child;
            if (known.has(result)) continue;
            known.add(result); next.push(result); added.push(result);
            if (track) { parents.push(mask); recipeMasks.push(child); }
          }
        }
        blocks >>= 32n;
        offset += 32;
      }
    }
    rounds.push({input: queue.length, checked, disjoint, new: next.length});
    queue = next;
  }
  return {initial, known, added, parents, recipeMasks, rounds};
}

export function encodeDeltas(values) {
  const ordered = [...values].sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
  const bytes = [];
  let last = 0n;
  for (const value of ordered) {
    let d = value - last;
    if (d <= 0n) throw Error("Duplicate or negative mask");
    while (d >= 128n) { bytes.push(128 | Number(d & 127n)); d >>= 7n; }
    bytes.push(Number(d)); last = value;
  }
  return Uint8Array.from(bytes);
}