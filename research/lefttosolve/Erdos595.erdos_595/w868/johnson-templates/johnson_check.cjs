'use strict';

function johnsonAudit() {
  const pop = mask => {
    let count = 0;
    for (; mask; mask &= mask - 1) count++;
    return count;
  };
  const rank = (set, position) => pop(set & ((1 << position) - 1));
  const totals = {templates: 0, K4_free_templates: 0, host_edges: 0,
                  host_triangles: 0, host_K4s: 0};
  const rows = [];
  for (let roles = 1; roles <= 5; roles++) {
    const n = 2 * roles + 1, ground = n + 2;
    const pairs = [];
    for (let i = 0; i < roles; i++) {
      for (let j = i + 1; j < roles; j++) pairs.push([i,j]);
    }
    const pairId = (i,j) => pairs.findIndex(([a,b]) =>
      a === Math.min(i,j) && b === Math.max(i,j));
    const vertices = [], tops = [];
    for (let mask = 0; mask < (1 << ground); mask++) {
      if (pop(mask) === n - 1) vertices.push(mask);
      if (pop(mask) === n) tops.push(mask);
    }
    const index = new Map(vertices.map((v,i) => [v,i]));
    const record = {roles, ground_size: ground, templates: 2 ** pairs.length,
                    host_vertices: vertices.length, tops_per_host: tops.length,
                    edges: 0, triangles: 0, k4s: 0, induced_pair_checks: 0};

    for (let mask = 0; mask < record.templates; mask++) {
      const present = (a,b) => {
        const id = pairId(a,b);
        return id >= 0 && !!(mask & (1 << id));
      };
      const expectedCodegree = pairs.map(([a,b]) => {
        let count = 0;
        for (let c = 0; c < roles; c++) {
          if (present(a,b) && present(a,c) && present(b,c)) count++;
        }
        return count;
      });
      let templateTriangles = 0, templateFours = 0;
      for (const [a,b] of pairs) {
        for (let c = b+1; c < roles; c++) {
          if (!present(a,b) || !present(a,c) || !present(b,c)) continue;
          templateTriangles++;
          for (let d = c+1; d < roles; d++) {
            if (present(a,d) && present(b,d) && present(c,d)) templateFours++;
          }
        }
      }

      // Construct adjacency from all PAIRS OF VERTICES, not from replicated tops.
      const adj = vertices.map(() => new Map());
      for (let i = 0; i < vertices.length; i++) {
        for (let j = i+1; j < vertices.length; j++) {
          const a = vertices[i], b = vertices[j], delta = a ^ b;
          if (pop(delta) !== 2) continue;
          const top = a | b, core = a & b;
          const x = Math.log2(delta & a), y = Math.log2(delta & b);
          const p = rank(top,x), q = rank(top,y);
          if ((p & 1) || (q & 1) || !present(p/2,q/2)) continue;
          if (rank(core,x) % 2 === rank(core,y) % 2) throw Error("same star parity");
          const edge = [top,pairId(p/2,q/2)];
          adj[i].set(j,edge);
          adj[j].set(i,edge);
        }
      }

      let edges = 0, triangles = 0, fours = 0;
      for (let i = 0; i < vertices.length; i++) {
        for (const [j,[top,edge]] of adj[i]) {
          if (j <= i) continue;
          edges++;
          let codegree = 0;
          for (const [v,[otherTop]] of adj[i]) {
            if (!adj[j].has(v)) continue;
            codegree++;
            if (otherTop !== top || adj[j].get(v)[0] !== top) throw Error("crossing triangle");
            if (v <= j) continue;
            triangles++;
            for (const w of adj[v].keys()) {
              if (w > v && adj[i].has(w) && adj[j].has(w)) fours++;
            }
          }
          if (codegree !== expectedCodegree[edge]) throw Error("wrong edge codegree");
        }
      }
      if (edges !== tops.length * pop(mask) ||
          triangles !== tops.length * templateTriangles ||
          fours !== tops.length * templateFours) throw Error("wrong decomposition totals");
      // Independently index the designated faces in every top and check inducedness.
      for (const top of tops) {
        const sorted = [];
        for (let z = 0; z < ground; z++) if (top & (1 << z)) sorted.push(z);
        for (const [i,j] of pairs) {
          const a = index.get(top ^ (1 << sorted[2*i]));
          const b = index.get(top ^ (1 << sorted[2*j]));
          if (adj[a].has(b) !== present(i,j)) throw Error("not an induced template");
          record.induced_pair_checks++;
        }
      }
      record.edges += edges;
      record.triangles += triangles;
      record.k4s += fours;
      if (templateFours === 0) totals.K4_free_templates++;
    }
    totals.templates += record.templates;
    totals.host_edges += record.edges;
    totals.host_triangles += record.triangles;
    totals.host_K4s += record.k4s;
    rows.push(record);
  }
  return {scope: "All 1,099 labelled graphs on one through five vertices, tested on a ground set with two points beyond a top; finite diagnostic only, not the universal proof or a Lean check.",
          ...totals, rows};
}

console.log(JSON.stringify(johnsonAudit(), null, 2));
