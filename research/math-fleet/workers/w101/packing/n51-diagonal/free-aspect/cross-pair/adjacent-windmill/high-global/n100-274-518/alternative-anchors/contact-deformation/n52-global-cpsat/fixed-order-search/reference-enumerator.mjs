/** Cell-grid enumeration and serialized-frontier controls for skyline pruning. */
export const referenceEnumerator = () => {
  function enumerateCells(labels, side, budget = 30000) {
    const cells = new Uint8Array(side * side);
    const placed = [];
    let nodes = 0;
    let interrupted = false;
    let answer = null;

    function visit(remaining) {
      if (nodes >= budget) {
        interrupted = true;
        return false;
      }
      nodes++;
      let first = 0;
      while (first < cells.length && cells[first]) first++;
      if (first === cells.length) {
        if (remaining !== 0) throw Error("Reference area conservation failed");
        answer = placed.map(tile => tile.slice());
        return true;
      }
      const left = first % side;
      const bottom = Math.floor(first / side);
      for (let index = labels.length - 1; index >= 0; index--) {
        if (!((remaining >>> index) & 1)) continue;
        const label = labels[index];
        for (const rotated of [0, 1]) {
          const width = label + rotated;
          const height = label + 1 - rotated;
          if (left + width > side || bottom + height > side) continue;
          let available = true;
          for (let y = bottom; y < bottom + height && available; y++) {
            for (let x = left; x < left + width; x++) {
              if (cells[y * side + x]) {
                available = false;
                break;
              }
            }
          }
          if (!available) continue;
          for (let y = bottom; y < bottom + height; y++) {
            for (let x = left; x < left + width; x++) cells[y * side + x] = 1;
          }
          placed.push([label, left, bottom, width, height]);
          if (visit((remaining ^ (2 ** index)) >>> 0)) return true;
          placed.pop();
          for (let y = bottom; y < bottom + height; y++) {
            for (let x = left; x < left + width; x++) cells[y * side + x] = 0;
          }
          if (interrupted) return false;
        }
      }
      return false;
    }

    const found = visit(2 ** labels.length - 1);
    return {
      status: found ? "packing" : interrupted ? "running" : "exhausted",
      nodes,
      tiles: answer,
    };
  }

  function replay(labels, side, tiles) {
    const seen = new Set();
    const cells = new Uint8Array(side * side);
    for (const [label, left, bottom, width, height] of tiles) {
      if (seen.has(label) || !labels.includes(label) ||
          ![left, bottom, width, height].every(Number.isInteger) ||
          left < 0 || bottom < 0 || left + width > side || bottom + height > side ||
          Math.min(width, height) !== label || Math.max(width, height) !== label + 1) {
        throw Error("Invalid positive tile");
      }
      seen.add(label);
      for (let y = bottom; y < bottom + height; y++) {
        for (let x = left; x < left + width; x++) {
          if (cells[y * side + x]++) throw Error("Positive tiles overlap");
        }
      }
    }
    if (seen.size !== labels.length || cells.some(value => value !== 1)) {
      throw Error("Positive tiles do not cover the square");
    }
  }

  function inventories() {
    const result = [];
    for (let mask = 1; mask < 1 << 10; mask++) {
      const labels = [];
      for (let index = 0; index < 10; index++) {
        if ((mask >>> index) & 1) labels.push(index + 1);
      }
      const area = labels.reduce((sum, label) => sum + label * (label + 1), 0);
      const side = Math.sqrt(area);
      if (Number.isInteger(side) && side <= 18 && labels.at(-1) + 1 <= side) {
        result.push({ labels, side });
      }
    }
    return result;
  }

  function review(factory, previousFactory = factory) {
    const current = factory();
    const previous = previousFactory();
    const rows = [];
    for (const { labels, side } of inventories()) {
      const reference = enumerateCells(labels, side);
      if (reference.status === "running") throw Error("Reference budget was insufficient");
      const plain = current.resume(current.start(labels, side), 30000);
      const symmetric = current.resume(current.start(labels, side, [], true), 30000);
      for (const result of [plain, symmetric]) {
        if (result.status !== reference.status) throw Error("Existence disagreement");
        if (result.status === "packing") replay(labels, side, result.tiles);
      }

      const direct = current.resume(current.start(labels, side), 123);
      let paused = current.start(labels, side);
      for (const budget of [1, 2, 3, 17, 100]) {
        paused = current.resume(JSON.parse(JSON.stringify(paused)), budget);
      }
      if (JSON.stringify(direct) !== JSON.stringify(paused)) {
        throw Error("Serialized pauses changed the DFS state");
      }

      const continuations = [];
      for (const oldBudget of [1, 2, 17, 123]) {
        const oldState = previous.resume(previous.start(labels, side), oldBudget);
        const continued = current.resume(JSON.parse(JSON.stringify(oldState)), 30000);
        if (continued.status !== reference.status) {
          throw Error("A previous-version frontier lost a completion");
        }
        if (continued.status === "packing") replay(labels, side, continued.tiles);
        continuations.push({ oldBudget, status: continued.status, nodes: continued.nodes });
      }

      rows.push({
        labels, side,
        reference: { status: reference.status, nodes: reference.nodes },
        plain: { status: plain.status, nodes: plain.nodes, metrics: plain.metrics },
        symmetry: { status: symmetric.status, nodes: symmetric.nodes, metrics: symmetric.metrics },
        serialized_pause_exact: true,
        continuations,
        packing: plain.status === "packing" ? plain.tiles : null,
      });
    }
    return {
      cases: rows.length,
      reference_completed: rows.length,
      positive_cases: rows.filter(row => row.reference.status === "packing").length,
      reference_nodes: rows.reduce((sum, row) => sum + row.reference.nodes, 0),
      plain_nodes: rows.reduce((sum, row) => sum + row.plain.nodes, 0),
      symmetric_nodes: rows.reduce((sum, row) => sum + row.symmetry.nodes, 0),
      serialized_pause_exact: true,
      completed_previous_frontiers: rows.length * 4,
      rows,
    };
  }

  return { enumerateCells, replay, inventories, review };
};
