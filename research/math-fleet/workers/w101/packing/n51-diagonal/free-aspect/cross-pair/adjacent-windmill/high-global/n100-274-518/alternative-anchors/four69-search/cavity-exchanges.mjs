export const makeCavityExchange = (base) => {
  function exchangeMoves(side, tiles, index, missing) {
    const removedLabel = tiles[index][0];
    const remaining = tiles.filter((_, position) => position !== index);
    const free = base.freeRectangles(side, remaining);
    const seen = new Set();
    const moves = [];
    for (const [x, y, width, height] of free) {
      for (const rotation of [0, 1]) {
        const w = missing + rotation;
        const h = missing + 1 - rotation;
        if (w > width || h > height) continue;
        for (const left of [x, x + width - w]) {
          for (const bottom of [y, y + height - h]) {
            const tile = [missing, left, bottom, w, h];
            const key = tile.join(",");
            if (seen.has(key)) continue;
            seen.add(key);
            const after = base.subtract(free, tile);
            moves.push({
              tile,
              free: after,
              missing: removedLabel,
              value: base.evaluate(after, removedLabel)
            });
          }
        }
      }
    }
    return moves;
  }

  function rank(value, missing, phase) {
    const area = missing * (missing + 1);
    const fraction = value.score / area;
    return phase === 0 ? 10000 * fraction - 0.5 * area :
      2 * value.score - area;
  }

  function search(side, initial, initialMissing, iterations, seed) {
    let randomState = seed >>> 0;
    const random = () => {
      randomState = (Math.imul(randomState, 1664525) + 1013904223) >>> 0;
      return randomState / 4294967296;
    };
    let tiles = initial.map(tile => tile.slice());
    let missing = initialMissing;
    let value = base.evaluate(base.freeRectangles(side, tiles), missing);
    let bestMissing = { missing, tiles: tiles.map(tile => tile.slice()), value };
    let bestDeficit = { ...bestMissing, deficit: missing * (missing + 1) - value.score };
    let accepted = 0;
    let tested = 0;
    let exchanges = 0;
    let available = 0;
    const improvements = [];
    let answer = value.insertion ? [...tiles, value.insertion] : null;
    let step = 0;
    for (; step < iterations && !answer; step++) {
      const index = Math.floor(random() * tiles.length);
      const exchange = random() < 0.55;
      const moves = exchange ?
        exchangeMoves(side, tiles, index, missing) :
        base.candidates(side, tiles, index, missing).map(move => ({ ...move, missing }));
      tested += moves.length;
      if (!moves.length) continue;
      available++;
      const phase = Math.floor(step / 1200) % 2;
      let proposed = moves[Math.floor(random() * moves.length)];
      if (random() < 0.75) {
        proposed = moves.reduce((a, b) =>
          rank(a.value, a.missing, phase) > rank(b.value, b.missing, phase) ? a : b);
      }
      const temperature = 40 + 1600 * Math.pow(1 - (step % 1200) / 1200, 2);
      const delta = rank(proposed.value, proposed.missing, phase) - rank(value, missing, phase);
      if (delta >= 0 || random() < Math.exp(delta / temperature)) {
        accepted++;
        if (exchange) exchanges++;
        tiles[index] = proposed.tile;
        missing = proposed.missing;
        value = proposed.value;
        const deficit = missing * (missing + 1) - value.score;
        if (missing < bestMissing.missing ||
            (missing === bestMissing.missing && value.score > bestMissing.value.score)) {
          bestMissing = { missing, tiles: tiles.map(tile => tile.slice()), value };
          improvements.push({ step, missing, deficit, kind: "minimum-missing-label" });
        }
        if (deficit < bestDeficit.deficit) {
          bestDeficit = { missing, tiles: tiles.map(tile => tile.slice()), value, deficit };
          improvements.push({ step, missing, deficit, kind: "minimum-area-deficit" });
        }
        if (value.insertion) answer = [...tiles, value.insertion];
      }
      if (step > 0 && step % 1500 === 0 && random() < 0.5) {
        const saved = random() < 0.5 ? bestMissing : bestDeficit;
        tiles = saved.tiles.map(tile => tile.slice());
        missing = saved.missing;
        value = base.evaluate(base.freeRectangles(side, tiles), missing);
      }
    }
    return { side, initialMissing, iterations: step, seed, accepted, tested, available,
      exchanges, bestMissing, bestDeficit, current: { tiles, missing, value }, answer, improvements };
  }

  return { exchangeMoves, search };
};
