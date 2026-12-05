function buildCertificate(bound = 16) {
  const database = [];
  function vertices(mask) {
    const out = [];
    while (mask) {
      const bit = mask & -mask;
      out.push(31 - Math.clz32(bit));
      mask ^= bit;
    }
    return out;
  }
  function pack(path) {
    return (path.length === 8 ? 2 ** 40 : 0) +
      path.reduce((code, v, i) => code + v * 32 ** i, 0);
  }
  function witnesses(graph, start) {
    const paths = new Map();
    function visit(path, mask) {
      const last = path[path.length - 1];
      for (const v of vertices(graph[last] & ~mask)) {
        const extension = path.concat(v);
        if (extension.length === 4 || extension.length === 8) {
          const current = paths.get(v);
          if (!current || current.length > extension.length) paths.set(v, extension);
        }
        if (extension.length < 8) visit(extension, mask | (1 << v));
      }
    }
    visit([start], 1 << start);
    return paths;
  }
  function choices(eligible, need, unused) {
    const selections = [];
    function select(pos, left, mask) {
      if (left === 0 || pos === eligible.length) {
        if (left <= unused) selections.push([mask, left]);
        return;
      }
      select(pos + 1, left, mask);
      select(pos + 1, left - 1, mask | (1 << eligible[pos]));
    }
    select(0, need, 0);
    return selections;
  }
  function visit(graph) {
    const n = graph.length;
    let selected;
    for (let v = 0; v < n; v++) {
      const missing = 3 - vertices(graph[v]).length;
      if (missing <= 0) continue;
      const blocked = witnesses(graph, v);
      const absent = vertices(((1 << n) - 1) & ~graph[v] & ~(1 << v));
      const available = absent.filter(x => !blocked.has(x));
      const options = choices(available, missing, bound - n);
      if (!selected || options.length < selected.options.length) {
        const denials = absent.filter(x => blocked.has(x)).map(x => pack(blocked.get(x)));
        selected = {v, options, denials};
      }
      if (!options.length) break;
    }
    if (!selected) throw Error('Minimum-degree counterexample: ' + graph);
    const {v, options, denials} = selected;
    const edges = graph.flatMap((row, a) =>
      vertices(row).filter(b => a < b).map(b => [a,b]));
    const moves = [];
    for (const [old, fresh] of options) {
      const successor = graph.concat(Array(fresh).fill(0));
      let cycle;
      for (const x of vertices(old)) {
        if (!cycle) cycle = witnesses(successor, v).get(x);
        successor[v] |= 1 << x;
        successor[x] |= 1 << v;
      }
      for (let i = n; i < successor.length; i++) {
        successor[v] |= 1 << i;
        successor[i] |= 1 << v;
      }
      const action = cycle ? 2 * pack(cycle) + 1 : 2 * visit(successor);
      moves.push([graph[v] | old, action, 0]);
    }
    database.push([n, edges, v, denials, moves]);
    return database.length - 1;
  }
  const root = visit([6,5,3]);
  return {bound, minimum_degree: 3, root_index:root, database};
}

const {writeFileSync} = require('node:fs');
const out = process.argv[2] || 'triangle16.json';
writeFileSync(out, JSON.stringify(buildCertificate(16)) + '\n');
