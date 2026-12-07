/** Transitive reduction of the two axis orders represented by a sequence pair. */
export function separationGraph(sequence) {
  const {p, q} = sequence;
  const n = p.length;
  const valid = order => order.length === n && new Set(order).size === n &&
    order.every(i => Number.isInteger(i) && 0 <= i && i < n);
  if (!valid(p) || !valid(q)) throw new Error("expected two slot permutations");
  const rank = Array(n);
  q.forEach((v, i) => {rank[v] = i;});
  const axes = [];
  for (let axis = 0; axis < 2; axis++) {
    const predecessors = Array.from({length:n}, () => []);
    const successors = Array.from({length:n}, () => []);
    const ancestors = Array(n).fill(0n);
    for (let t = 0; t < n; t++) {
      const i = p[t];
      let covered = 0n;
      for (let h = t - 1; h >= 0; h--) {
        const j = p[h];
        if ((rank[j] < rank[i]) !== (axis === 0)) continue;
        const bit = 1n << BigInt(j);
        if (covered & bit) continue;
        predecessors[i].push(j);
        successors[j].push(i);
        covered |= bit | ancestors[j];
      }
      ancestors[i] = covered;
    }
    axes.push({predecessors, successors});
  }
  return {order:p.slice(), axes};
}

function interfaceCuts(graph, side) {
  const result = [], seen = new Set();
  for (let axis = 0; axis < 2; axis++) {
    const {predecessors, successors} = graph.axes[axis];
    const n = graph.order.length;
    function add(positive, negative, equality, bound = 0) {
      const a = new Set(positive), b = new Set(negative);
      for (const i of positive) {
        if (b.has(i)) {a.delete(i); b.delete(i);}
      }
      if (!a.size && !b.size) return;
      const left = [...a].sort((i,j) => i-j), right = [...b].sort((i,j) => i-j);
      const key = JSON.stringify([axis,left,right,equality,bound]);
      if (seen.has(key)) return;
      seen.add(key);
      result.push({axis:1-axis, positive:left, negative:right, equality, bound});
    }

    add(graph.order.filter(i => !predecessors[i].length), [], true, side);
    add(graph.order.filter(i => !successors[i].length), [], true, side);

    // Separate receiving and sending copies even for a tile with both kinds of interface.
    const visited = new Set();
    for (let i = 0; i < n; i++) {
      if (visited.has(i) || !successors[i].length) continue;
      const queue = [i];
      visited.add(i);
      for (let j = 0; j < queue.length; j++) {
        const v = queue[j];
        const adjacent = v < n ? successors[v].map(w => w+n) : predecessors[v-n];
        for (const u of adjacent) {
          if (!visited.has(u)) {visited.add(u); queue.push(u);}
        }
      }
      add(queue.filter(v => v<n), queue.filter(v => v>=n).map(v => v-n), true);
    }

    for (const adjacent of [successors, predecessors]) {
      for (let i = 0; i < n; i++) {
        if (!adjacent[i].length) continue;
        add([i], adjacent[i], false);
        for (let j = i+1; j < n; j++) {
          if (!adjacent[j].some(v => adjacent[i].includes(v))) continue;
          const neighbors = [...new Set([...adjacent[i], ...adjacent[j]])];
          add([i,j], neighbors, false);
          for (let k = j+1; k < n; k++) {
            if (adjacent[k].some(v => neighbors.includes(v))) {
              add([i,j,k], [...new Set([...neighbors,...adjacent[k]])], false);
            }
          }
        }
      }
    }
  }
  return result;
}

// A choice 2*j+r assigns labels[j] and the horizontal side labels[j]+r to the slot.
function lengthOf(labels, choice, axis) {
  return labels[choice >> 1] + ((choice & 1) ^ axis);
}

function enforceCuts(cuts, domains, labels) {
  for (const cut of cuts) {
    const slots = [...cut.positive,...cut.negative];
    const terms = slots.map((i,j) => domains[i].map(choice =>
      (j < cut.positive.length ? 1 : -1) * lengthOf(labels,choice,cut.axis)));
    const minima = terms.map(values => Math.min(...values));
    const target = cut.bound - minima.reduce((a,b) => a+b, 0);
    const maximum = terms.reduce((a,values) => a + Math.max(...values), 0);
    if (target < 0 || (cut.equality && maximum < cut.bound)) return false;
    if (!cut.equality && maximum <= cut.bound) continue;
    const offsets = terms.map((values,j) => values.map(v => v-minima[j]));
    const prefix = [1n], suffix = [];
    if (cut.equality) {
      const cap = (1n << BigInt(target+1)) - 1n;
      for (const values of offsets) {
        const before = prefix.at(-1);
        let next = 0n;
        for (const v of new Set(values)) if (v <= target) next |= before << BigInt(v);
        prefix.push(next & cap);
      }
      if (!(prefix.at(-1) & (1n << BigInt(target)))) return false;
      suffix[slots.length] = 1n << BigInt(target);
      for (let j = slots.length-1; j >= 0; j--) {
        let next = 0n;
        for (const v of new Set(offsets[j])) if (v <= target) next |= suffix[j+1] >> BigInt(v);
        suffix[j] = next;
      }
    }
    for (let j = 0; j < slots.length; j++) {
      const i = slots[j];
      domains[i] = domains[i].filter((_,t) => {
        const offset = offsets[j][t];
        return offset <= target && (!cut.equality || !!((prefix[j] << BigInt(offset)) & suffix[j+1]));
      });
      if (!domains[i].length) return false;
    }
  }
  return true;
}
function axisDomains(graph, domains, labels, side, axis) {
  const {predecessors, successors} = graph.axes[axis];
  const bit = value => 1n << BigInt(value);
  const first = mask => (mask & -mask).toString(2).length-1;
  const last = mask => mask.toString(2).length-1;
  const slots = domains.map(choices => {
    const lengths = new Map();
    for (const choice of choices) {
      const length = lengthOf(labels,choice,axis);
      if (length <= side) lengths.set(length,bit(side-length+1)-1n);
    }
    return lengths;
  });
  const starts = [], ends = [];
  let changed = true;
  while (changed) {
    changed = false;
    for (let i = 0; i < slots.length; i++) {
      starts[i] = 0n;
      ends[i] = 0n;
      for (const [length,mask] of slots[i]) {
        starts[i] |= mask;
        ends[i] |= mask << BigInt(length);
      }
      if (!starts[i]) return null;
    }
    for (let i = 0; i < slots.length; i++) {
      let lower = 0, upper = side;
      let incoming = predecessors[i].length ? 0n : 1n;
      let outgoing = successors[i].length ? 0n : bit(side);
      for (const j of predecessors[i]) {
        incoming |= ends[j];
        lower = Math.max(lower,first(ends[j]));
      }
      for (const j of successors[i]) {
        outgoing |= starts[j];
        upper = Math.min(upper,last(starts[j]));
      }
      for (const [length,old] of slots[i]) {
        let next = 0n;
        if (lower <= upper-length) {
          const range = (bit(upper-length+1)-1n) ^ (bit(lower)-1n);
          next = old & incoming & (outgoing >> BigInt(length)) & range;
        }
        if (next === old) continue;
        changed = true;
        if (next) slots[i].set(length,next); else slots[i].delete(length);
      }
      if (!slots[i].size) return null;
    }
  }
  for (let i = 0; i < slots.length; i++) {
    domains[i] = domains[i].filter(choice => slots[i].has(lengthOf(labels,choice,axis)));
    if (!domains[i].length) return null;
  }
  return {slots, starts, ends, firstStart:starts.map(first), lastEnd:ends.map(last)};
}

function possibleInterfaces(graph, coordinates) {
  const axes = [];
  for (let axis = 0; axis < 2; axis++) {
    const along = coordinates[axis], across = coordinates[1-axis], old = graph.axes[axis];
    const predecessors = graph.order.map(() => []), successors = graph.order.map(() => []);
    for (const i of graph.order) {
      for (const j of old.predecessors[i]) {
        if (!(along.ends[j] & along.starts[i])) continue;
        if (across.firstStart[j] >= across.lastEnd[i] || across.firstStart[i] >= across.lastEnd[j]) continue;
        predecessors[i].push(j);
        successors[j].push(i);
      }
    }
    for (const i of graph.order) {
      if ((old.predecessors[i].length && !predecessors[i].length) ||
          (old.successors[i].length && !successors[i].length)) return null;
    }
    axes.push({predecessors,successors});
  }
  return {order:graph.order,axes};
}

function distinctLabels(domains) {
  const matched = new Int32Array(domains.length).fill(-1);
  function augment(i, seen) {
    for (const value of domains[i]) {
      const label = value >> 1;
      if (seen[label]) continue;
      seen[label] = 1;
      if (matched[label] < 0 || augment(matched[label],seen)) {
        matched[label] = i;
        return true;
      }
    }
    return false;
  }
  return domains.every((_,i) => augment(i,new Uint8Array(domains.length)));
}

/** Necessary test for a full square tiling on the complete pairwise separation orders. */
export function supportedDomains(graph, labels, side, allowed) {
  const n = labels.length, domains = allowed.map(row => [...row]);
  if (n !== graph.order.length || n !== domains.length ||
      !Number.isSafeInteger(side) || side < 1 ||
      labels.some(k => !Number.isSafeInteger(k) || k < 1) || new Set(labels).size !== n ||
      domains.some(row => row.some(v => !Number.isInteger(v) || v < 0 || v >= 2*n)) ||
      labels.reduce((a,k) => a+k*(k+1),0) !== side*side) throw new Error("invalid exact-area inventory");
  if (domains.some(row => !row.length)) return null;
  const originalCuts = interfaceCuts(graph,side);
  const count = () => domains.reduce((sum,row) => sum+row.length,0);
  let before;
  do {
    before = count();
    if (!enforceCuts(originalCuts,domains,labels)) return null;
    const fixed = new Map();
    for (let i = 0; i < n; i++) {
      const id = domains[i][0] >> 1;
      if (domains[i].every(value => (value >> 1) === id)) {
        if (fixed.has(id)) return null;
        fixed.set(id,i);
      }
    }
    for (let i = 0; i < n; i++) {
      domains[i] = domains[i].filter(value => !fixed.has(value >> 1) || fixed.get(value >> 1) === i);
      if (!domains[i].length) return null;
    }
    const x = axisDomains(graph,domains,labels,side,0);
    if (!x) return null;
    const y = axisDomains(graph,domains,labels,side,1);
    if (!y) return null;
    const possible = possibleInterfaces(graph,[x,y]);
    if (!possible || !enforceCuts(interfaceCuts(possible,side),domains,labels)) return null;
  } while (count() !== before);
  return distinctLabels(domains) ? domains : null;
}
/** Exhaust the supplied domains or return an explicit node-limit status. */
export function assignOnOrders(graph, labels, side, allowed, limit = 10000) {
  if (!Number.isSafeInteger(limit) || limit < 0) throw new Error("invalid node limit");
  let nodes = 0, capped = false, answer = null;
  function search(initial) {
    if (++nodes > limit) {capped = true; return false;}
    const domains = supportedDomains(graph,labels,side,initial);
    if (!domains) return false;
    let branch = -1;
    for (let i = 0; i < domains.length; i++) {
      if (domains[i].length > 1 && (branch < 0 || domains[i].length < domains[branch].length)) branch = i;
    }
    if (branch >= 0) {
      for (const choice of domains[branch]) {
        const next = domains.slice();
        next[branch] = [choice];
        if (search(next)) return true;
        if (capped) return false;
      }
      return false;
    }
    const sizes = [0,1].map(axis => domains.map(row => lengthOf(labels,row[0],axis)));
    const origins = [0,1].map(axis => {
      const positions = Array(domains.length).fill(0);
      for (const i of graph.order) {
        for (const j of graph.axes[axis].predecessors[i]) {
          positions[i] = Math.max(positions[i],positions[j]+sizes[axis][j]);
        }
        if (positions[i]+sizes[axis][i] > side) throw new Error("invalid singleton bounds");
      }
      return positions;
    });
    answer = domains.map((row,i) => [
      labels[row[0] >> 1],origins[0][i],origins[1][i],sizes[0][i],sizes[1][i],
    ]);
    return true;
  }
  search(allowed);
  return {nodes,capped,answer};
}
