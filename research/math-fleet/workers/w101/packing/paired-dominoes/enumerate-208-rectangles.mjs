import {readFileSync} from "node:fs";

function catalogueRectangles(labels, side) {
  const rectangles = [];
  const known = new Set();
  function record(mask, width, height, construction) {
    const a = Math.min(width, height);
    const b = Math.max(width, height);
    const key = [mask, a, b].join("/");
    if (a <= 0 || b > side || known.has(key)) return;
    known.add(key);
    rectangles.push({mask, a, b, shape: construction});
  }
  function index(map, key, rectangle) {
    if (!map.has(key)) map.set(key, []);
    map.get(key).push(rectangle);
  }
  labels.forEach((label, i) => record(1 << i, label, label + 1, [label]));
  const layers = [];
  for (;;) {
    const initial = rectangles.length;
    const oriented = [];
    const byWidth = new Map();
    const byHeight = new Map();
    const byDimensions = new Map();
    for (let i = 0; i < initial; i++) {
      const {a, b, mask} = rectangles[i];
      const widths = a === b ? [a] : [a, b];
      for (const w of widths) {
        const h = a + b - w;
        const r = {i, w, h, mask};
        oriented.push(r);
        index(byWidth, w, r);
        index(byHeight, h, r);
        index(byDimensions, [w, h].join("/"), r);
      }
    }
    for (const compatible of byWidth.values()) {
      for (let j = 0; j < compatible.length; j++) {
        const p = compatible[j];
        for (const q of compatible.slice(0, j)) {
          if (!(p.mask & q.mask)) record(p.mask | q.mask, p.w, p.h + q.h, ["join", p.i, p.w, q.i, q.w]);
        }
      }
    }
    const afterJoins = rectangles.length;
    for (const core of oriented) {
      for (const top of oriented) {
        if ((core.mask & top.mask) || top.w <= core.w || top.h + core.h >= side) continue;
        const rightEdges = byWidth.get(top.w - core.w) || [];
        const leftEdges = byHeight.get(top.h + core.h) || [];
        for (const right of rightEdges) {
          const firstTwo = core.mask | top.mask;
          if ((firstTwo & right.mask) || right.h <= core.h || right.h + top.h > side) continue;
          for (const left of leftEdges) {
            const firstThree = firstTwo | right.mask;
            if ((firstThree & left.mask) || left.w + top.w > side) continue;
            const dimensions = [left.w + core.w, right.h - core.h].join("/");
            for (const bottom of byDimensions.get(dimensions) || []) {
              const firstFour = firstThree | left.mask;
              if (firstFour & bottom.mask) continue;
              const children = [core, top, right, bottom, left].flatMap(r => [r.i, r.w]);
              record(firstFour | bottom.mask, left.w + top.w, top.h + right.h, ["windmill", ...children]);
            }
          }
        }
      }
    }
    layers.push({old: initial, joins: afterJoins - initial, windmills: rectangles.length - afterJoins});
    if (rectangles.length === initial) return {rows: rectangles, iters: layers};
  }
}

function renderRectangle(rows, i, width) {
  const {a, b, shape} = rows[i];
  if (width !== a && width !== b) throw Error("Width incompatible with rectangle");
  if (shape.length === 1) return [[shape[0], 0, 0, width, a + b - width]];
  function height(index, orientedWidth) {
    return rows[index].a + rows[index].b - orientedWidth;
  }
  function place(index, orientedWidth, x, y) {
    return renderRectangle(rows, index, orientedWidth).map(([k, u, v, w, h]) => [k, x + u, y + v, w, h]);
  }
  let naturalWidth, naturalHeight, tiles;
  if (shape[0] === "join") {
    const [, upper, w, lower, lowerWidth] = shape;
    naturalWidth = w;
    naturalHeight = height(upper, w) + height(lower, lowerWidth);
    tiles = [...place(upper, w, 0, 0), ...place(lower, lowerWidth, 0, height(upper, w))];
  } else {
    const [, c, cw, t, tw, r, rw, s, sw, l, lw] = shape;
    const th = height(t, tw), ch = height(c, cw);
    naturalWidth = tw + lw;
    naturalHeight = th + height(r, rw);
    tiles = [...place(c, cw, lw, th), ...place(t, tw, lw, 0), ...place(r, rw, lw + cw, th),
      ...place(s, sw, 0, th + ch), ...place(l, lw, 0, 0)];
  }
  if (naturalWidth === width) return tiles;
  if (naturalHeight !== width) throw Error("Invalid parent dimensions");
  return tiles.map(([k, x, y, w, h]) => [k, y, x, h, w]);
}

function checkRectangle(tiles, expectedLabels, width, height) {
  const used = new Set(), cells = new Uint8Array(width * height);
  for (const [k, x, y, w, h] of tiles) {
    if (used.has(k) || Math.min(w, h) !== k || Math.max(w, h) !== k + 1) throw Error("Invalid inventory");
    if (x < 0 || y < 0 || x + w > width || y + h > height) throw Error("Tile crosses boundary");
    used.add(k);
    for (let v = y; v < y + h; v++)
      for (let u = x; u < x + w; u++)
        if (cells[v * width + u]++) throw Error("Overlapping tiles");
  }
  if (!cells.every(cell => cell === 1) || used.size !== expectedLabels.length || !expectedLabels.every(k => used.has(k))) throw Error("Incomplete rectangle");
}

const cases = JSON.parse(readFileSync(new URL("./two-boards-with-208.json", import.meta.url), "utf8"));
for (const input of cases) {
  const {labels, side} = input.complement;
  const {rows, iters} = catalogueRectangles(labels, side);
  let checked = 0;
  for (const [i, rectangle] of rows.entries()) {
    const inventory = labels.filter((_, j) => rectangle.mask & (1 << j));
    for (const width of new Set([rectangle.a, rectangle.b])) {
      const tiles = renderRectangle(rows, i, width);
      checkRectangle(tiles, inventory, width, rectangle.a + rectangle.b - width);
      checked++;
      if (rectangle.shape[0] === "windmill" && width === rectangle.a) console.log(JSON.stringify({width, height: rectangle.b, tiles}));
    }
  }
  console.log(JSON.stringify({prefix: input.prefix, rectangles: rows.length, checked, layers: iters}));
}
