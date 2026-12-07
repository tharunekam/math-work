export const createGapSlotExchangeSearch = (gate, verify) => {
  function substituteCycle(certificate, changedIndex, newLabel, gapIndex, missing) {
    const cycle = certificate.cycle.map(edge => {
      const reason = { ...edge.reason };
      let weight = edge.weight;
      if (reason.kind === "tile_lower" || reason.kind === "tile_upper") {
        const replacement = reason.index === changedIndex ? newLabel :
          reason.index === gapIndex ? missing : reason.label;
        weight += (reason.kind === "tile_lower" ? 1 : -1) * (replacement - reason.label);
        reason.label = replacement;
      }
      return { ...edge, weight, reason };
    });
    return { status: "positive_cycle",
      excess: cycle.reduce((sum, edge) => sum + edge.weight, 0), cycle };
  }

  function search(data, missing, originalCertificates) {
    const originalPositive = data.tiles.map((tile, index) => [index, tile[0]]);
    const swaps = [];
    const surviving = [];
    let checkedTargets = 0;
    let reusedCycles = 0;
    let freshCycles = 0;
    for (let index = 0; index < data.tiles.length; index++) {
      const released = data.tiles[index][0];
      const positive = originalPositive.map(([slot, label]) => [slot, slot === index ? missing : label]);
      const tiles = data.tiles.map((tile, slot) => slot === index ? [missing, ...tile.slice(1)] : tile.slice());
      const candidate = { ...data, tiles };
      const base = gate.solve(candidate, positive);
      if (base.status === "positive_cycle") {
        verify(candidate, released, -1, base);
        swaps.push({ index, released, base });
        continue;
      }
      const targets = [];
      for (let target = 0; target < data.gaps.length; target++) {
        checkedTargets++;
        const gapIndex = data.tiles.length + target;
        const reused = substituteCycle(originalCertificates[target].result, index, missing, gapIndex, released);
        if (reused.excess > 0) {
          verify(candidate, released, target, reused);
          reusedCycles++;
          targets.push({ target, status: "updated_original_cycle", excess: reused.excess });
          continue;
        }
        const result = gate.solve(candidate, [...positive, [gapIndex, released]]);
        if (result.status === "positive_cycle") {
          verify(candidate, released, target, result);
          freshCycles++;
          targets.push({ target, result });
        } else {
          const row = { index, released, replacement: missing, target, result };
          targets.push({ target, status: result.status });
          surviving.push(row);
        }
      }
      swaps.push({ index, released, base, targets });
    }
    return { swaps, surviving, checkedTargets, reusedCycles, freshCycles };
  }

  return { substituteCycle, search };
};
