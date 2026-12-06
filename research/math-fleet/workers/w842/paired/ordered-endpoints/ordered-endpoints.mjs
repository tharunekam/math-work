import {pathToFileURL} from "node:url";

// Each row fixes every color role. The proof note explains the mode numbers.
export const witnesses = [
  {"m": 578, "c": 10490, "a": 37, "b": 268, "aa": 1, "bb": 3, "at": 2, "bt": 2, "ab": 2},
  {"m": 652, "c": 11992, "a": 66, "b": 178, "aa": 0, "bb": 3, "at": 2, "bt": 0, "ab": 2},
  {"m": 652, "c": 15282, "a": 30, "b": 492, "aa": 0, "bb": 3, "at": 2, "bt": 0, "ab": 2},
  {"m": 652, "c": 15633, "a": 161, "b": 16, "aa": 2, "bb": 3, "at": 2, "bt": 0, "ab": 2},
  {"m": 652, "c": 15988, "a": 58, "b": 270, "aa": 0, "bb": 3, "at": 2, "bt": 0, "ab": 2},
  {"m": 653, "c": 12938, "a": 104, "b": 118, "d": 2, "aa": 3, "bb": 3, "dd": 0, "at": 1, "bt": 2, "dt": 0, "ab": 2, "ad": 2, "bd": 3},
  {"m": 796, "c": 15631, "a": 153, "b": 25, "aa": 2, "bb": 3, "at": 2, "bt": 0, "ab": 2},
  {"m": 805, "c": 12625, "a": 59, "b": 206, "aa": 0, "bb": 3, "at": 2, "bt": 2, "ab": 2},
  {"m": 873, "c": 13914, "a": 29, "b": 447, "aa": 3, "bb": 3, "at": 2, "bt": 2, "ab": 2},
  {"m": 1045, "c": 16345, "a": 81, "b": 194, "d": 2, "aa": 3, "bb": 3, "dd": 0, "at": 0, "bt": 0, "dt": 1, "ab": 2, "ad": 2, "bd": 3}
];

export function verifyOrderedTemplate(row) {
  const {m, c, a, b} = row;
  const d = row.d ?? 0;
  const sizes = [a, b, d];
  const within = [row.aa, row.bb, row.dd ?? 0];
  const tails = [row.at, row.bt, row.dt ?? 0];
  const cross = [[0, row.ab, row.ad ?? 0], [0, 0, row.bd ?? 0], [0, 0, 0]];
  const zCount = d + 1;
  const xStride = (b + 1) * zCount;
  const prefix = new Uint32Array((a + 1) * xStride);
  const shared = new Map();
  let colors = 1;
  prefix[0] = 1;

  function paint(kind, leftGroup, rightGroup, leftIndex, rightIndex, predicate) {
    if (kind === 0) return;
    let id;
    if (kind === 1) id = "shared";
    if (kind === 3) id = "left-" + leftIndex;
    if (kind === 4) id = "right-" + rightIndex;
    if (id !== undefined) {
      const key = leftGroup + ":" + rightGroup + ":" + id;
      const earlier = shared.get(key);
      if (earlier) {
        if (earlier.some((x, i) => x > predicate[i])) {
          throw new Error("A shared color has no least prefix");
        }
        return;
      }
      shared.set(key, predicate.slice());
    }
    prefix[predicate[0] * xStride + predicate[1] * zCount + predicate[2]]++;
    colors++;
  }

  const vertices = [];
  for (let group = 0; group < sizes.length; group++) {
    for (let index = 1; index <= sizes[group]; index++) {
      vertices.push([group, index]);
    }
  }
  for (let j = 0; j < vertices.length; j++) {
    const [group, index] = vertices[j];
    const needed = [0, 0, 0];
    needed[group] = index;
    paint(tails[group], group, "tail", index, 0, needed);
    for (let i = 0; i < j; i++) {
      const [otherGroup, otherIndex] = vertices[i];
      const minima = [0, 0, 0];
      minima[otherGroup] = otherIndex;
      minima[group] = index;
      const kind = otherGroup === group ? within[group] : cross[otherGroup][group];
      paint(kind, otherGroup, group, otherIndex, index, minima);
    }
  }
  if (colors !== c) throw new Error("Full palette mismatch: " + colors + " vs " + c);
  const shape = [a + 1, b + 1, d + 1];
  const strides = [xStride, zCount, 1];
  for (let axis = 0; axis < 3; axis++) {
    const stride = strides[axis];
    for (let i = 0; i < prefix.length; i++) {
      if (Math.floor(i / stride) % shape[axis] > 0) prefix[i] += prefix[i - stride];
    }
  }
  if (prefix.includes(m) || prefix.at(-1) !== c) {
    throw new Error("Forbidden prefix or inconsistent full count");
  }

  const triangle = n => n * (n - 1) / 2;
  function internal(mode, n) {
    if (mode === 0) return 0;
    if (mode === 1) return Number(n >= 2);
    if (mode === 2) return triangle(n);
    if (mode === 3) return Math.max(0, n - 1);
    throw new Error("Unknown within-class mode");
  }
  function tail(mode, n) {
    return mode === 2 ? n : mode === 1 ? Number(n > 0) : 0;
  }
  function between(mode, x, y) {
    if (x === 0 || y === 0 || mode === 0) return 0;
    return [0, 1, x * y, x, y][mode];
  }
  for (let x = 0; x <= a; x++) {
    for (let y = 0; y <= b; y++) {
      for (let z = 0; z <= d; z++) {
        const chosen = [x, y, z];
        let total = 1;
        for (let i = 0; i < 3; i++) {
          total += internal(within[i], chosen[i]) + tail(tails[i], chosen[i]);
          for (let j = i + 1; j < 3; j++) {
            total += between(cross[i][j], chosen[i], chosen[j]);
          }
        }
        if (total !== prefix[x * xStride + y * zCount + z]) {
          throw new Error("Independent cardinality formula disagrees");
        }
      }
    }
  }
  const n = vertices.length;
  return {target: m, total: c, anchors: n, finiteEdges: triangle(n), attachments: n, prefixPalettes: prefix.length};
}

export function verifyAll() {
  const reports = witnesses.map(verifyOrderedTemplate);
  return {
    witnesses: reports.length,
    finiteEdges: reports.reduce((sum, row) => sum + row.finiteEdges, 0),
    attachments: reports.reduce((sum, row) => sum + row.attachments, 0),
    prefixPalettes: reports.reduce((sum, row) => sum + row.prefixPalettes, 0),
    reports,
  };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  console.log(JSON.stringify(verifyAll(), null, 2));
}
