#!/usr/bin/env node

function auditFrontier() {
  const ceiling = 865n;
  const depth = Array.from({length: 12}, (_, rank) => ({rank, rows: 0, binarySplits: 0, setBits: 0}));
  const survivors = [];
  const deadline = rank => Math.floor(667 * rank ** 3 / 1331);

  function insert(old, entry) {
    const p = BigInt(entry);
    const q = ceiling - p;
    const grid = [...old];
    for (let plus = 0; plus <= 3; plus++) {
      for (let minus = 1; minus <= 2; minus++) {
        const at = 3 * plus + minus;
        grid[at] |= grid[at - 1] << q;
      }
    }
    for (let plus = 1; plus <= 3; plus++) {
      for (let minus = 0; minus <= 2; minus++) {
        const at = 3 * plus + minus;
        grid[at] |= grid[at - 3] << p;
      }
    }
    return grid;
  }

  function binary(fuel, offset, mask, bits, record) {
    if (mask === 0n) return;
    if (fuel === 0) {
      bits.push(offset);
      return;
    }
    record.binarySplits++;
    const width = 2 ** (fuel - 1);
    binary(fuel - 1, offset, mask % (1n << BigInt(width)), bits, record);
    binary(fuel - 1, offset + width, mask >> BigInt(width), bits, record);
  }

  function sparse(mask) {
    const bits = [];
    while (mask > 0n) {
      const bit = mask.toString(2).length - 1;
      bits.push(bit);
      mask %= 1n << BigInt(bit);
    }
    return bits;
  }

  function visit(row, grid) {
    const rank = row.length;
    if (rank === 12) {
      survivors.push(row);
      return;
    }
    const record = depth[rank];
    record.rows++;
    const cap = deadline(rank + 1);
    const max = (1n << BigInt(cap + 1)) - 1n;
    const lower = (1n << BigInt(row.at(-1) + 1)) - 1n;
    const one = grid[11] >> (2n * ceiling);
    const two = grid[10] >> ceiling;
    const choices = max & ~(lower | one);
    const sorted = [];
    binary(Math.max(1, Math.floor(Math.log2(cap)) + 1), 0, choices, sorted, record);
    const reversed = sparse(choices);
    if (sorted.length !== reversed.length ||
        sorted.some((entry, i) => entry !== reversed[reversed.length - 1 - i])) {
      throw new Error("candidate traversal mismatch at " + row);
    }
    record.setBits += reversed.length;
    for (const entry of reversed) {
      if (((two >> BigInt(2 * entry)) & 1n) === 0n) {
        visit([...row, entry], insert(grid, entry));
      }
    }
  }

  const seed = Array(12).fill(0n);
  seed[0] = 1n;
  visit([0], insert(seed, 0));
  const add = key => depth.reduce((n, rec) => n + rec[key], 0);
  return {objective: "global 12-term deadline floor(667*i^3/1331)",
          positive_depth_rows: add("rows"), terminal_rows: survivors,
          nonempty_binary_splits: add("binarySplits"), individual_set_bits: add("setBits"),
          by_depth: depth.filter(record => record.rows)};
}

console.log(JSON.stringify(auditFrontier(), null, 2));
