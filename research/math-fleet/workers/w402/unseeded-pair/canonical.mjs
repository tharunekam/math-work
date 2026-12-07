function canonical(graph, marks) {
  const n = graph.length;
  const bits = (row, j) => (row >>> j) & 1;
  function refine(parts) {
    for (;;) {
      const refined = [];
      for (const part of parts) {
        const bySignature = new Map();
        for (const i of part) {
          const signature = parts.map(set => set.reduce((s, j) => s + bits(graph[i], j), 0)).join(",");
          if (!bySignature.has(signature)) bySignature.set(signature, []);
          bySignature.get(signature).push(i);
        }
        for (const key of [...bySignature.keys()].sort()) refined.push(bySignature.get(key));
      }
      if (parts.length === refined.length) return refined;
      parts = refined;
    }
  }
  function complete(parts) {
    parts = refine(parts);
    const split = parts.findIndex(set => set.length > 1);
    if (split < 0) {
      const order = parts.map(set => set[0]);
      const matrix = order.map(i => order.map(j => bits(graph[i],j)).join("")).join("/");
      return {matrix, order};
    }
    let best = null;
    for (const v of parts[split]) {
      const branch = [...parts.slice(0,split), [v], parts[split].filter(i => i !== v), ...parts.slice(split+1)];
      const candidate = complete(branch);
      if (!best || candidate.matrix < best.matrix) best = candidate;
    }
    return best;
  }
  const ordinary = Array.from({length:n-2}, (_, i) => i+2);
  return complete(marks ? [[0],[1],ordinary] : [[0,1],ordinary]);
}
export {canonical};
