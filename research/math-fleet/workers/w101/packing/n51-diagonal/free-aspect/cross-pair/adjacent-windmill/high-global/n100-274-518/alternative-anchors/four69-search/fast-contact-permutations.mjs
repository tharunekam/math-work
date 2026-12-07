export default (difference, linear, optimize, cycleCut) => {
  function advance(data, missing, target, state = null, options = {}) {
    const original = [...data.tiles.map(tile => tile[0]), missing];
    const current = state ? JSON.parse(JSON.stringify(state)) : {
      original, cuts: [], labels: original.slice(), passes: [], geometry: [], moves: 0
    };
    const started = Date.now();
    const maximumMs = options.milliseconds ?? 15000;
    const keys = new Set(current.cuts.map(cut => cut.constant + "|" + cut.coefficients.join(",")));
    let status = "search_limit";
    while (Date.now() - started < maximumMs) {
      const remaining = Math.max(1, maximumMs - (Date.now() - started));
      const attempt = optimize(original, current.cuts, {
        initialLabels: current.labels,
        moves: options.movesPerPass ?? 5000,
        milliseconds: Math.min(remaining, options.millisecondsPerPass ?? 4000),
        seed: (options.seed ?? 1) + current.passes.length,
        blockMoves: true,
        breakout: true
      });
      current.labels = attempt.labels;
      current.moves += attempt.moves;
      current.passes.push(attempt);
      if (attempt.status !== "satisfies_cuts") continue;
      const labels = attempt.labels;
      const candidate = { ...data, tiles: data.tiles.map((tile, index) =>
        [labels[index], ...tile.slice(1)]) };
      const positive = candidate.tiles.map((tile, index) => [index, tile[0]]);
      positive.push([data.tiles.length + target, labels[labels.length - 1]]);
      const gate = difference.solve(candidate, positive);
      let result = gate;
      let cut;
      if (gate.status === "positive_cycle") {
        cut = cycleCut(data, target, gate);
      } else {
        result = linear.solve(candidate, labels[labels.length - 1], target, {
          rounds: options.rounds ?? 64,
          pivotLimit: options.pivotLimit ?? 30000
        });
        if (result.status === "packing") {
          current.geometry.push({ labels, gate, result });
          current.result = result;
          status = "packing";
          break;
        }
        cut = result.certificate;
      }
      current.geometry.push({ labels, gate, result });
      if (!cut) { status = "uncertified_geometry_result"; break; }
      const key = cut.constant + "|" + cut.coefficients.join(",");
      if (keys.has(key)) throw new Error("duplicate violated geometry inequality");
      const violation = cut.constant + cut.coefficients.reduce(
        (sum, coefficient, index) => sum + coefficient * labels[index], 0);
      if (violation <= 0) throw new Error("geometry inequality does not reject its source");
      keys.add(key);
      current.cuts.push(cut);
    }
    current.status = status;
    current.elapsedMs = (current.elapsedMs || 0) + Date.now() - started;
    return current;
  }
  return { advance };
};
