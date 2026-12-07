import {readFileSync} from "node:fs";
import {fileURLToPath} from "node:url";

function *readIncreasing(bytes) {
  let mask = 0n, part = 0n, shift = 0n;
  for (const byte of bytes) {
    part |= BigInt(byte & 127) << shift;
    if (byte & 128) {
      shift += 7n;
      continue;
    }
    if (!part) throw Error("nonpositive mask delta");
    mask += part;
    yield mask;
    part = shift = 0n;
  }
  if (shift) throw Error("incomplete integer");
}

function readDatabase(universe, target, size) {
  const word = Array.from({ length: 5 }, () => new Uint32Array(size));
  const peak = new Uint8Array(size);
  const area = new Uint32Array(size);
  const head = new Int32Array(65536).fill(-1);
  const next = new Int32Array(size);
  const areaByte = Array.from({ length: 20 }, () => new Uint32Array(256));
  for (let byte = 1; byte < 256; byte++) {
    const bit = byte & -byte;
    for (let group = 0; group < 20; group++) {
      const k = group * 8 + Math.log2(bit) + 1;
      areaByte[group][byte] = areaByte[group][byte - bit] + k * (k + 1);
    }
  }
  const selected = [], stream = readIncreasing(target);
  let wanted = stream.next(), index = 0;
  for (const mask of readIncreasing(universe)) {
    if (!wanted.done && mask === wanted.value) {
      selected.push(index);
      wanted = stream.next();
    }
    if (!wanted.done && wanted.value < mask) throw Error("missing target");
    let tail = mask, total = 0, column = 0, last = 0;
    while (tail) {
      if (column === 5) throw Error("label exceeds 160");
      last = Number(tail & 0xffffffffn);
      word[column][index] = last;
      for (let j = 0; j < 4; j++) total += areaByte[column * 4 + j][(last >>> (8 * j)) & 255];
      column++;
      tail >>= 32n;
    }
    if (!Number.isInteger(Math.sqrt(total))) throw Error("source area is not a square");
    peak[index] = 32 * (column - 1) + 32 - Math.clz32(last);
    area[index] = total;
    const low = word[0][index] & 65535;
    next[index] = head[low];
    head[low] = index++;
  }
  if (!wanted.done || index !== size) throw Error("incomplete input universe");
  return { word, peak, area, next, head, selected };
}

function completePrefixCovers(db, root, maxN = 160) {
  const getWords = id => db.word.map(column => column[id]);
  const asHex = id => {
    let value = 0n;
    for (let i = 4; i >= 0; i--) value = (value << 32n) | BigInt(db.word[i][id]);
    return value.toString(16);
  };
  const rootWords = getWords(root);
  const union = rootWords.slice();
  const candidates = [];
  const availableLow = (~rootWords[0]) & 65535;
  let pattern = availableLow;
  for (;;) {
    for (let id = db.head[pattern]; id >= 0; id = db.next[id]) {
      if (db.peak[id] > maxN) continue;
      let conflict = false;
      for (let w = 0; w < 5; w++) {
        if (rootWords[w] & db.word[w][id]) { conflict = true; break; }
      }
      if (conflict) continue;
      candidates.push(id);
      for (let w = 0; w < 5; w++) union[w] |= db.word[w][id];
    }
    if (!pattern) break;
    pattern = (pattern - 1) & availableLow;
  }
  let upper = 0;
  while (upper < maxN && (union[upper >> 5] & (1 << (upper & 31)))) upper++;
  const result = { adjacent: candidates.length, unionUpper: upper, tested: 0, nodes: 0, full: [] };
  if (upper < db.peak[root]) return result;

  const stack = [root];
  function cover(remaining, pool) {
    result.nodes++;
    if (remaining.every(word => !word)) return true;
    const counts = new Uint32Array(160);
    for (const id of pool) {
      for (let i = 0; i < 5; i++) {
        let bits = db.word[i][id];
        while (bits) {
          const bit = (bits & -bits) >>> 0;
          counts[32 * i + 31 - Math.clz32(bit)]++;
          bits = (bits ^ bit) >>> 0;
        }
      }
    }
    let best = -1, minimum = Infinity;
    for (let i = 0; i < 5; i++) {
      let bits = remaining[i] >>> 0;
      while (bits) {
        const bit = (bits & -bits) >>> 0;
        const index = i * 32 + 31 - Math.clz32(bit);
        if (counts[index] < minimum) {
          minimum = counts[index];
          best = index;
          if (!minimum) return false;
        }
        bits = (bits ^ bit) >>> 0;
      }
    }
    for (const id of pool) {
      if (!(db.word[best >> 5][id] & (1 << (best & 31)))) continue;
      const residual = remaining.map((word, i) => (word ^ db.word[i][id]) >>> 0);
      const next = pool.filter(other => {
        for (let j = 0; j < 5; j++) if (db.word[j][id] & db.word[j][other]) return false;
        return true;
      });
      stack.push(id);
      if (cover(residual, next)) return true;
      stack.pop();
    }
    return false;
  }

  for (let n = db.peak[root]; n <= upper; n++) {
    const area = n * (n + 1) * (n + 2) / 3;
    if (area % 4 || area <= db.area[root]) continue;
    const residual = rootWords.map((word, i) => {
      const k = Math.max(0, Math.min(32, n - 32 * i));
      return (word ^ (k === 32 ? 0xffffffff : 2 ** k - 1)) >>> 0;
    });
    const local = [], combined = [0,0,0,0,0];
    for (const id of candidates) {
      if (db.peak[id] > n) continue;
      local.push(id);
      for (let w = 0; w < 5; w++) combined[w] |= db.word[w][id];
    }
    if (residual.some((word, i) => word & ~combined[i])) continue;
    result.tested++;
    if (cover(residual, local)) {
      if (stack.length < 2) throw Error("one-square result");
      result.full.push([n, stack.map(asHex)]);
      stack.length = 1;
    }
  }
  return result;
}

export { readDatabase, completePrefixCovers };

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const [universe, target, first = "0", last = "304630"] = process.argv.slice(2);
  if (!universe || !target) throw Error("Supply the two unsigned-LEB128 files from build-expanded-physical.py");
  const db = readDatabase(readFileSync(universe), readFileSync(target), 1809513);
  const record = { first: Number(first), end: Math.min(Number(last), db.selected.length), adjacent: 0, unionPossible: 0, cases: 0, nodes: 0, full: [] };
  for (let i = record.first; i < record.end; i++) {
    const id = db.selected[i], r = completePrefixCovers(db, id);
    record.adjacent += r.adjacent;
    record.unionPossible += Number(r.unionUpper >= db.peak[id]);
    record.cases += r.tested;
    record.nodes += r.nodes;
    record.full.push(...r.full);
  }
  console.log(JSON.stringify(record));
}
