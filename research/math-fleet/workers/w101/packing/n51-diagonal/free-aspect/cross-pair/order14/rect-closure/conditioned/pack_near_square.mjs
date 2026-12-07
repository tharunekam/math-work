/** Find disjoint integer placements in a square. Empty rectangles may overlap one
 * another, so every occupied rectangle cuts every empty rectangle it intersects. */
export function packNearSquare(side, panels, order, random) {
  const placed = [], skipped = [];
  let free = [[0, 0, side, side]], area = 0;
  for (const id of order) {
    const [u, v] = panels[id];
    let best = null, bestScore = -Infinity;
    for (const [x, y, w, h] of free) {
      for (const [a, b] of u === v ? [[u, v]] : [[u, v], [v, u]]) {
        if (a > w || b > h) continue;
        const dx = w - a, dy = h - b;
        for (const xx of dx ? [x, x + dx] : [x]) {
          for (const yy of dy ? [y, y + dy] : [y]) {
            let contact = ((xx === 0 || xx + a === side) ? b : 0)
              + ((yy === 0 || yy + b === side) ? a : 0);
            for (const [, X, Y, W, H] of placed) {
              if (X + W === xx || xx + a === X)
                contact += Math.max(0, Math.min(yy + b, Y + H) - Math.max(yy, Y));
              if (Y + H === yy || yy + b === Y)
                contact += Math.max(0, Math.min(xx + a, X + W) - Math.max(xx, X));
            }
            const score = contact + 0.5 * (a + b) / (1 + Math.min(dx, dy))
              - Math.sqrt((dx + 1) * (dy + 1)) * 0.35 + random() * 0.21 * (a + b);
            if (score > bestScore) { bestScore = score; best = [id, xx, yy, a, b]; }
          }
        }
      }
    }
    if (!best) { skipped.push(id); continue; }
    placed.push(best);
    const [, X, Y, A, B] = best;
    area += A * B;
    const next = [];
    for (const r of free) {
      const [x, y, w, h] = r;
      if (x + w <= X || X + A <= x || y + h <= Y || Y + B <= y) { next.push(r); continue; }
      if (x < X) next.push([x, y, X-x, h]);
      if (X + A < x + w) next.push([X+A, y, x+w-X-A, h]);
      if (y < Y) next.push([x, y, w, Y-y]);
      if (Y + B < y + h) next.push([x, Y+B, w, y+h-Y-B]);
    }
    free = next.filter(([x,y,w,h], i) => !next.some(([X,Y,W,H], j) =>
      j !== i && X <= x && Y <= y && x+w <= X+W && y+h <= Y+H
      && (w*h < W*H || j < i)));
  }
  return {uncovered: side * side - area, placed, skipped};
}
export function searchNearSquare(side, panels, trials, seed) {
  let state = seed >>> 0;
  function random() { state = (Math.imul(1664525, state) + 1013904223) >>> 0; return state / 4294967296; }
  let best;
  for (let t = 0; t < trials; t++) {
    const noise = t === 0 ? 0 : random() * 0.85;
    const order = panels.map(([u,v], i) => [i, Math.log(u * v) + noise * (2 * random() - 1)])
      .sort((a,b) => b[1] - a[1] || a[0] - b[0]).map(a=>a[0]);
    const result = packNearSquare(side, panels, order, random);
    if (!best || result.uncovered < best.uncovered) best = {...result, trial:t, seed};
    if (!best.uncovered) break;
  }
  return best;
}
