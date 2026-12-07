export const cavityTools = (() => {
  function subtract(free, tile) {
    const [, x, y, width, height] = tile;
    const right = x + width;
    const top = y + height;
    const pieces = [];
    for (const [left, bottom, w, h] of free) {
      const farRight = left + w;
      const farTop = bottom + h;
      if (left >= right || bottom >= top || farRight <= x || farTop <= y) {
        pieces.push([left, bottom, w, h]);
        continue;
      }
      if (left < x) pieces.push([left, bottom, x - left, h]);
      if (bottom < y) pieces.push([left, bottom, w, y - bottom]);
      if (farRight > right) pieces.push([right, bottom, farRight - right, h]);
      if (farTop > top) pieces.push([left, top, w, farTop - top]);
    }
    return pieces.filter(([x, y, w, h], index) =>
      !pieces.some(([u, v, a, b], other) =>
        index !== other && u <= x && v <= y && u + a >= x + w && v + b >= y + h &&
        (u !== x || v !== y || a !== w || b !== h || other < index)));
  }

  function freeRectangles(side, tiles) {
    let free = [[0, 0, side, side]];
    for (const tile of tiles) free = subtract(free, tile);
    return free;
  }

  function evaluate(free, missing) {
    let best = 0;
    let hole = null;
    let insertion = null;
    let secondary = 0;
    for (const rect of free) {
      const [x, y, width, height] = rect;
      const upright = Math.min(width, missing) * Math.min(height, missing + 1);
      const rotated = Math.min(width, missing + 1) * Math.min(height, missing);
      const covered = Math.max(upright, rotated);
      secondary += covered * covered;
      if (covered > best) {
        best = covered;
        hole = rect;
      }
      if (width >= missing && height >= missing + 1) {
        insertion = [missing, x, y, missing, missing + 1];
      }
      if (width >= missing + 1 && height >= missing) {
        insertion = [missing, x, y, missing + 1, missing];
      }
    }
    return { score: best, secondary, hole, insertion };
  }

  function candidates(side, tiles, index, missing) {
    const original = tiles[index];
    const label = original[0];
    const removed = freeRectangles(side, tiles.filter((_, i) => i !== index));
    const seen = new Set();
    const moves = [];
    for (const [x, y, width, height] of removed) {
      for (const rotation of [0, 1]) {
        const w = label + rotation;
        const h = label + 1 - rotation;
        if (w > width || h > height) continue;
        for (const left of [x, x + width - w]) {
          for (const bottom of [y, y + height - h]) {
            const tile = [label, left, bottom, w, h];
            const key = tile.join(",");
            if (key === original.join(",") || seen.has(key)) continue;
            seen.add(key);
            const free = subtract(removed, tile);
            moves.push({ tile, free, value: evaluate(free, missing) });
          }
        }
      }
    }
    return moves;
  }

  function search(side, initial, missing, steps, seed, state = null) {
    let randomState = seed >>> 0;
    const random = () => {
      randomState = (Math.imul(randomState, 1664525) + 1013904223) >>> 0;
      return randomState / 4294967296;
    };
    let tiles = state ? state.current.map(t => t.slice()) : initial.map(t => t.slice());
    let free = freeRectangles(side, tiles);
    let current = evaluate(free, missing);
    let best = state ? state.best : { tiles: tiles.map(t => t.slice()), ...current };
    let accepted = 0;
    let tested = 0;
    let available = 0;
    const improvements = [];
    let answer = null;
    if (current.insertion) answer = [...tiles, current.insertion];
    for (let step = 0; step < steps && !answer; step++) {
      let index = Math.floor(random() * tiles.length);
      if (current.hole && random() < 0.70) {
        const [x, y, width, height] = current.hole;
        const trial = [];
        for (let i = 0; i < tiles.length; i++) {
          const [, u, v, w, h] = tiles[i];
          const gapX = Math.max(0, u - x - width, x - u - w);
          const gapY = Math.max(0, v - y - height, y - v - h);
          trial.push([i, gapX + gapY + random() * 100]);
        }
        trial.sort((a, b) => a[1] - b[1]);
        index = trial[Math.floor(random() * Math.min(8, trial.length))][0];
      }
      const moves = candidates(side, tiles, index, missing);
      tested += moves.length;
      if (!moves.length) continue;
      available++;
      let proposed = moves[Math.floor(random() * moves.length)];
      if (random() < 0.70) {
        proposed = moves.reduce((a, b) => a.value.score > b.value.score ? a : b);
      }
      const temperature = 30 + 1100 * Math.pow(1 - (step % 1000) / 1000, 2);
      const delta = proposed.value.score - current.score;
      if (delta >= 0 || random() < Math.exp(delta / temperature)) {
        accepted++;
        tiles[index] = proposed.tile;
        free = proposed.free;
        current = proposed.value;
        if (current.score > best.score) {
          best = { tiles: tiles.map(t => t.slice()), ...current };
          improvements.push({ step, score: current.score, hole: current.hole });
        }
        if (current.insertion) answer = [...tiles, current.insertion];
      }
      if (step > 0 && step % 1200 === 0 && random() < 0.50) {
        tiles = best.tiles.map(t => t.slice());
        free = freeRectangles(side, tiles);
        current = evaluate(free, missing);
      }
    }
    return { side, missing, steps, seed, accepted, tested, available, best,
             current: tiles, currentScore: current.score, answer, improvements };
  }

  return { subtract, freeRectangles, evaluate, candidates, search };
})();
