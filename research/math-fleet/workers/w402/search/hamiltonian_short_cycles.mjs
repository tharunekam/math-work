import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const data = JSON.parse(readFileSync(new URL('../checker/hamiltonian-short-cycles.json', import.meta.url), 'utf8'));

// A chord plus a simple path of length 3 or 7 creates the forbidden cycle.
function hasPath(graph, start, end, length) {
  function visit(current, remaining, used) {
    if (remaining === 1) return graph[current].includes(end);
    for (const next of graph[current]) {
      if (next !== end && !used.has(next)) {
        used.add(next);
        const found = visit(next, remaining - 1, used);
        used.delete(next);
        if (found) return true;
      }
    }
    return false;
  }
  return visit(start, length, new Set([start]));
}

function completions(n, marked) {
  const graph = Array.from({ length: n }, (_, i) => [(i + n - 1) % n, (i + 1) % n]);
  const done = Array(n).fill(false);
  if (marked !== null) done[marked] = true;
  let recursive_nodes = 0, open_extensions = 0, blocked_edges = 0, completions = 0;
  function search() {
    recursive_nodes++;
    const u = done.indexOf(false);
    if (u < 0) {
      completions++;
      return;
    }
    done[u] = true;
    for (let v = u + 1; v < n; v++) {
      if (done[v] || graph[u].includes(v)) continue;
      if (hasPath(graph, u, v, 3) || hasPath(graph, u, v, 7)) {
        blocked_edges++;
        continue;
      }
      open_extensions++;
      done[v] = true;
      graph[u].push(v);
      graph[v].push(u);
      search();
      graph[u].pop();
      graph[v].pop();
      done[v] = false;
    }
    done[u] = false;
  }
  search();
  return { n, mark: marked, recursive_nodes, open_extensions, blocked_edges, completions };
}

// The least vertex is first and the second vertex is less than the last,
// choosing exactly one of the two directions of every simple undirected cycle.
function countCycles(graph) {
  const counts = {};
  for (let start = 0; start < graph.length; start++) {
    const path = [start], visited = new Set(path);
    function visit(u) {
      for (const v of graph[u]) {
        if (v === start && path.length >= 3 && path[1] < u) {
          counts[path.length] = (counts[path.length] || 0) + 1;
        }
        if (v <= start || visited.has(v)) continue;
        path.push(v);
        visited.add(v);
        visit(v);
        visited.delete(v);
        path.pop();
      }
    }
    visit(start);
  }
  return counts;
}

for (const row of data.exclusions) {
  assert.equal(row.mark, row.n % 2 === 0 ? null : 0);
  assert.deepEqual(completions(row.n, row.mark), row);
  assert.equal(row.completions, 0);
}

for (const record of data.witnesses) {
  const { n, adj, degree_histogram, cycle_counts, example_16, example_hamilton } = record;
  assert.equal(adj.length, n);
  const degrees = {};
  for (const [u, neighbors] of adj.entries()) {
    assert.equal(new Set(neighbors).size, neighbors.length);
    for (const v of neighbors) {
      assert.ok(Number.isInteger(v) && 0 <= v && v < n && u !== v && adj[v].includes(u));
    }
    degrees[neighbors.length] = (degrees[neighbors.length] || 0) + 1;
  }
  assert.deepEqual(degrees, degree_histogram);
  assert.deepEqual(countCycles(adj), cycle_counts);
  for (const [cycle, length] of [[example_16, 16], [example_hamilton, n]]) {
    assert.equal(cycle.length, length);
    assert.equal(new Set(cycle).size, length);
    assert.ok(cycle.every((v, i) => adj[v].includes(cycle[(i + 1) % length])));
  }
  assert.equal(cycle_counts[4] || 0, 0);
  assert.equal(cycle_counts[8] || 0, 0);
}
console.log('Verified seven exclusions and three explicit witnesses.');
