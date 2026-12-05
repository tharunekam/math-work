"use strict";

// Enumerate simple labeled graphs by fixing all neighbors of v with index > v.
function enumerate(degrees, visit) {
  const n = degrees.length;
  const remaining = degrees.slice();
  const graph = Array(n).fill(0);
  function row(v) {
    if (v === n) { visit(graph); return; }
    function choose(w, needed) {
      if (needed === 0) { row(v + 1); return; }
      for (let u = w; u <= n - needed; u++) {
        if (remaining[u] === 0) continue;
        remaining[u]--;
        graph[u] |= 1 << v;
        graph[v] |= 1 << u;
        choose(u + 1, needed - 1);
        graph[u] ^= 1 << v;
        graph[v] ^= 1 << u;
        remaining[u]++;
      }
    }
    choose(v + 1, remaining[v]);
  }
  row(0);
}

function check(condition, message) { if (!condition) throw new Error(message); }
function vertices(mask) {
  const result = [];
  for (let m = mask; m; m &= m - 1) result.push(31 - Math.clz32(m & -m));
  return result;
}
function bridgeless(graph, mask) {
  // Tarjan lowlinks are computed in the specified induced subgraph.
  const times = Array(graph.length).fill(0);
  let clock = 0, bridge = false;
  function dfs(v, parent) {
    let low = times[v] = ++clock;
    for (let edges = graph[v] & mask; edges; edges &= edges - 1) {
      const w = 31 - Math.clz32(edges & -edges);
      if (!times[w]) {
        const next = dfs(w, v);
        if (next > times[v]) bridge = true;
        low = Math.min(low, next);
      } else if (w !== parent) {
        low = Math.min(low, times[w]);
      }
    }
    return low;
  }
  dfs(vertices(mask)[0], -1);
  return !bridge && clock === vertices(mask).length;
}
function verifyCycle(graph, cycle, size) {
  check(cycle.length === size && new Set(cycle).size === size, "length or simplicity");
  for (let i = 0; i < size; i++) {
    check(graph[cycle[i]] & (1 << cycle[(i + 1) % size]), "missing cycle edge");
  }
}

function hasDyadic(graph,mask) {
  const vs=vertices(mask);
  for (let i=0;i<vs.length;i++) for (let j=0;j<i;j++) {
    const common=(graph[vs[i]] & graph[vs[j]] & mask);
    if (common && (common & (common-1))) return 4;
  }
  if(vs.length<8)return 0;
  for(const start of vs) {
    function recur(v,used,depth) {
      if(depth===8)return Boolean(graph[v] & (1<<start));
      let m=graph[v] & mask & ~used & ~((1<<(start+1))-1);
      for(;m;m&=m-1){const bit=m & -m;if(recur(31-Math.clz32(bit),used|bit,depth+1))return true;}
      return false;
    }
    if(recur(start,1<<start,1))return 8;
  }
  return 0;
}
function run(n) {
  const counts = {vertices:n, labeled:0, connected_bridgeless:0,
    root_neighbors_nonadjacent:0, triangle_with_unlinked_exits:0,
    triangle_with_equal_exits:0, triangle_with_adjacent_exits:0,
    terminal_paths:0, checked_lifts:0,original_shortest_dyadic:{0:0,4:0,8:0},deleted_shortest_dyadic:{0:0,4:0,8:0}};
  const all = (1 << n) - 1;
  enumerate([2, ...Array(n-1).fill(3)], graph => {
    counts.labeled++;
    if (!bridgeless(graph, all)) return;
    counts.connected_bridgeless++;
    const originalDyadic=hasDyadic(graph,all);
    counts.original_shortest_dyadic[originalDyadic]++;
    const [a,b] = vertices(graph[0]);
    const triangle = Boolean(graph[a] & (1 << b));
    let keep = all ^ 1, x = a, y = b;
    if (triangle) {
      [x] = vertices(graph[a] & ~(1 | (1 << b)));
      [y] = vertices(graph[b] & ~(1 | (1 << a)));
      if (x === y) {
        verifyCycle(graph, [0,a,x,b], 4);
        counts.triangle_with_equal_exits++;
        return;
      }
      if (graph[x] & (1 << y)) {
        verifyCycle(graph, [a,x,y,b], 4);
        counts.triangle_with_adjacent_exits++;
        return;
      }
      counts.triangle_with_unlinked_exits++;
      keep ^= (1 << a) | (1 << b);
    } else {
      counts.root_neighbors_nonadjacent++;
    }
    const marked = graph.map((neighbors,v) => keep & (1 << v) ? neighbors & keep : 0);
    check(!(marked[x] & (1 << y)), "marked edge already present");
    marked[x] |= 1 << y;
    marked[y] |= 1 << x;
    check(vertices(keep).every(v => vertices(marked[v]).length === 3), "cubic degrees");
    check(bridgeless(marked,keep), "completed graph is disconnected or has a bridge");
    marked[x] ^= 1 << y;
    marked[y] ^= 1 << x;
    check(vertices(keep).every(v => marked[v] === (graph[v] & keep)), "marked edge deletion");
    const deletedDyadic=hasDyadic(marked,keep); counts.deleted_shortest_dyadic[deletedDyadic]++;
    check(!deletedDyadic||originalDyadic,"cycle transfer to original graph");
    const path = [x];
    function trace(v, used) {
      if (v === y) {
        counts.terminal_paths++;
        const length = path.length - 1;
        if (triangle) {
          verifyCycle(graph, [...path,b,a], length+3);
          verifyCycle(graph, [...path,b,0,a], length+4);
          counts.checked_lifts += 2;
        } else {
          verifyCycle(graph, [...path,0], length+2);
          counts.checked_lifts++;
        }
        return;
      }
      for (let edges = marked[v] & ~used; edges; edges &= edges-1) {
        const bit = edges & -edges;
        const w = 31-Math.clz32(bit);
        path.push(w);
        trace(w,used|bit);
        path.pop();
      }
    }
    trace(x,1<<x);
  });
  return counts;
}

function verifyNine() {
  const rows = [3,5,7,9].map(run);
  const small = rows.slice(0,3);
  check(small.reduce((s,r)=>s+r.connected_bridgeless,0)===816, "small graph cross-check");
  check(small.reduce((s,r)=>s+r.checked_lifts,0)===6144, "small path cross-check");
  // Suppressing a nontriangular root in a nine-vertex labeled graph gives a
  // cubic graph on the eight other labels and a choice of one of twelve edges.
  let cubic = 0;
  enumerate(Array(8).fill(3), graph => {
    if (bridgeless(graph,255)) cubic++;
  });
  check(rows[3].root_neighbors_nonadjacent===12*cubic, "marked cubic cross-check");
  // In the triangle case with nonadjacent exits, choose the two root
  // neighbors and a directed marked edge of a cubic graph on the six others.
  let cubicSix = 0;
  enumerate(Array(6).fill(3), graph => {
    if (bridgeless(graph,63)) cubicSix++;
  });
  check(rows[3].triangle_with_unlinked_exits===28*18*cubicSix, "triangle expansion cross-check");
  return {root:0,labeled_cubic_bridgeless_on_eight:cubic,labeled_cubic_bridgeless_on_six:cubicSix,orders:rows};
}
if (typeof module !== "undefined" && require.main === module) {
  console.log(JSON.stringify(verifyNine(),null,2));
}
