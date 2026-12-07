export default () => {
  function bitCount(value) {
    let count = 0;
    while (value) {
      value &= value - 1n;
      count++;
    }
    return count;
  }

  function firstBit(value) {
    const low = Number(value & 0xffffffffn);
    if (low) return 31 - Math.clz32(low & -low);
    const middle = Number((value >> 32n) & 0xffffffffn);
    if (middle) return 63 - Math.clz32(middle & -middle);
    const high = Number(value >> 64n);
    return 95 - Math.clz32(high & -high);
  }

  function lastBit(value) {
    const high = Number(value >> 64n);
    if (high) return 95 - Math.clz32(high);
    const middle = Number((value >> 32n) & 0xffffffffn);
    if (middle) return 63 - Math.clz32(middle);
    return 31 - Math.clz32(Number(value & 0xffffffffn));
  }

  function model(original, cuts) {
    const labels = original.slice().sort((a, b) => a - b);
    const count = labels.length;
    if (count > 96 || new Set(labels).size !== count) throw new Error("unsupported label set");
    const bits = labels.map((_, index) => 1n << BigInt(index));
    const full = (1n << BigInt(count)) - 1n;
    const terms = cuts.map(cut => {
      if (cut.coefficients.length !== count) throw new Error("cut dimension");
      return {
        constant: cut.constant,
        terms: cut.coefficients.map((coefficient, slot) => ({ coefficient, slot }))
          .filter(term => term.coefficient)
      };
    });
    const degree = Array(count).fill(0);
    for (const cut of terms) {
      for (const term of cut.terms) degree[term.slot]++;
    }

    const pairs = new Map();
    for (const cut of terms) {
      if (cut.terms.length !== 2) continue;
      const [left, right] = cut.terms;
      const key = left.slot + "," + right.slot;
      if (!pairs.has(key)) pairs.set(key, { left: left.slot, right: right.slot, cuts: [] });
      pairs.get(key).cuts.push(cut);
    }
    const binary = [...pairs.values()].map(pair => {
      const forward = labels.map((left, leftIndex) => {
        let supported = 0n;
        for (let rightIndex = 0; rightIndex < count; rightIndex++) {
          if (leftIndex === rightIndex) continue;
          const right = labels[rightIndex];
          if (pair.cuts.every(cut => cut.constant + cut.terms[0].coefficient * left +
              cut.terms[1].coefficient * right <= 0)) supported |= bits[rightIndex];
        }
        return supported;
      });
      const backward = labels.map((_, rightIndex) => {
        let supported = 0n;
        for (let leftIndex = 0; leftIndex < count; leftIndex++) {
          if (forward[leftIndex] & bits[rightIndex]) supported |= bits[leftIndex];
        }
        return supported;
      });
      return { left: pair.left, right: pair.right, forward, backward };
    });

    function through(upper) {
      let end = 0;
      while (end < count && labels[end] <= upper) end++;
      return (1n << BigInt(end)) - 1n;
    }

    function from(lower) {
      let start = 0;
      while (start < count && labels[start] < lower) start++;
      return full ^ ((1n << BigInt(start)) - 1n);
    }

    function allDifferent(domains) {
      const owner = Array(count).fill(-1);
      const matched = Array(count).fill(-1);
      function augment(slot, seen) {
        let candidates = domains[slot];
        while (candidates) {
          const index = firstBit(candidates);
          candidates &= candidates - 1n;
          if (seen[index]) continue;
          seen[index] = true;
          if (owner[index] < 0 || augment(owner[index], seen)) {
            owner[index] = slot;
            matched[slot] = index;
            return true;
          }
        }
        return false;
      }
      const order = Array.from({ length: count }, (_, slot) => slot)
        .sort((a, b) => bitCount(domains[a]) - bitCount(domains[b]) || a - b);
      for (const slot of order) {
        if (!augment(slot, Array(count).fill(false))) return { feasible: false, changed: false };
      }

      const adjacency = domains.map(domain => {
        const neighbors = [];
        while (domain) {
          const index = firstBit(domain);
          domain &= domain - 1n;
          neighbors.push(owner[index]);
        }
        return neighbors;
      });
      const discovered = Array(count).fill(-1);
      const low = Array(count).fill(0);
      const onStack = Array(count).fill(false);
      const component = Array(count).fill(-1);
      const stack = [];
      let clock = 0;
      let components = 0;
      function visit(slot) {
        discovered[slot] = low[slot] = clock++;
        stack.push(slot);
        onStack[slot] = true;
        for (const next of adjacency[slot]) {
          if (discovered[next] < 0) {
            visit(next);
            low[slot] = Math.min(low[slot], low[next]);
          } else if (onStack[next]) {
            low[slot] = Math.min(low[slot], discovered[next]);
          }
        }
        if (low[slot] !== discovered[slot]) return;
        while (true) {
          const next = stack.pop();
          onStack[next] = false;
          component[next] = components;
          if (next === slot) break;
        }
        components++;
      }
      for (let slot = 0; slot < count; slot++) if (discovered[slot] < 0) visit(slot);
      let changed = false;
      for (let slot = 0; slot < count; slot++) {
        let domain = domains[slot];
        let supported = 0n;
        while (domain) {
          const index = firstBit(domain);
          domain &= domain - 1n;
          if (component[slot] === component[owner[index]]) supported |= bits[index];
        }
        if (supported !== domains[slot]) {
          domains[slot] = supported;
          changed = true;
        }
      }
      return { feasible: true, changed, matched };
    }

    function propagate(domains, statistics = {}) {
      let changed = true;
      while (changed) {
        statistics.rounds = (statistics.rounds || 0) + 1;
        changed = false;
        let assigned = 0n;
        for (const domain of domains) {
          if (!domain) return false;
          if (!(domain & (domain - 1n))) {
            if (assigned & domain) return false;
            assigned |= domain;
          }
        }
        for (let slot = 0; slot < count; slot++) {
          if (!(domains[slot] & (domains[slot] - 1n))) continue;
          const next = domains[slot] & (full ^ assigned);
          if (!next) return false;
          if (next !== domains[slot]) { domains[slot] = next; changed = true; }
        }

        for (const cut of terms) {
          let minimum = cut.constant;
          const best = [];
          for (const term of cut.terms) {
            const label = labels[term.coefficient > 0 ?
              firstBit(domains[term.slot]) : lastBit(domains[term.slot])];
            best.push(label);
            minimum += term.coefficient * label;
          }
          if (minimum > 0) return false;
          for (let index = 0; index < cut.terms.length; index++) {
            const { slot, coefficient } = cut.terms[index];
            const boundary = best[index] - minimum / coefficient;
            const mask = coefficient > 0 ? through(Math.floor(boundary)) : from(Math.ceil(boundary));
            const next = domains[slot] & mask;
            if (!next) return false;
            if (next !== domains[slot]) { domains[slot] = next; changed = true; }
          }
        }

        for (const pair of binary) {
          for (const [slot, other, support] of [
            [pair.left, pair.right, pair.forward],
            [pair.right, pair.left, pair.backward]
          ]) {
            let remaining = domains[slot];
            let next = 0n;
            while (remaining) {
              const index = firstBit(remaining);
              remaining &= remaining - 1n;
              if (support[index] & domains[other]) next |= bits[index];
            }
            if (!next) return false;
            if (next !== domains[slot]) { domains[slot] = next; changed = true; }
          }
        }

        const matching = allDifferent(domains);
        statistics.matchings = (statistics.matchings || 0) + 1;
        if (!matching.feasible) return false;
        changed ||= matching.changed;
      }
      return true;
    }

    function search(options = {}, frontier = null) {
      const stack = frontier ? frontier.map(row => row.map(mask => BigInt("0x" + mask))) :
        [Array(count).fill(full)];
      const answers = [];
      const statistics = { nodes: 0, failures: 0, rounds: 0, matchings: 0, deepest: 0 };
      const preferred = options.preferred || original;
      const started = Date.now();
      const limit = options.nodes ?? 10000;
      const milliseconds = options.milliseconds ?? 20000;
      while (stack.length && statistics.nodes < limit && Date.now() - started < milliseconds) {
        const domains = stack.pop();
        statistics.nodes++;
        if (!propagate(domains, statistics)) { statistics.failures++; continue; }
        const remaining = domains.map(bitCount);
        const assigned = remaining.filter(size => size === 1).length;
        statistics.deepest = Math.max(statistics.deepest, assigned);
        if (assigned === count) {
          const answer = domains.map(domain => labels[firstBit(domain)]);
          for (const cut of cuts) {
            let value = cut.constant;
            for (let slot = 0; slot < count; slot++) value += cut.coefficients[slot] * answer[slot];
            if (value > 0) throw new Error("invalid completed assignment");
          }
          answers.push(answer);
          if (answers.length >= (options.answers ?? 1)) break;
          continue;
        }
        let chosen = -1;
        let score = Infinity;
        for (let slot = 0; slot < count; slot++) {
          if (remaining[slot] === 1) continue;
          const current = remaining[slot] / Math.max(1, degree[slot]);
          if (current < score) { score = current; chosen = slot; }
        }
        let candidates = domains[chosen];
        let value = -1;
        let distance = Infinity;
        while (candidates) {
          const index = firstBit(candidates);
          candidates &= candidates - 1n;
          const current = Math.abs(labels[index] - preferred[chosen]);
          if (current < distance) { distance = current; value = index; }
        }
        const excluded = domains.slice();
        excluded[chosen] &= full ^ bits[value];
        if (excluded[chosen]) stack.push(excluded);
        domains[chosen] = bits[value];
        stack.push(domains);
      }
      return {
        status: answers.length ? "assignments" : stack.length ? "search_limit" : "exhausted",
        statistics,
        elapsedMs: Date.now() - started,
        answers,
        frontier: stack.map(row => row.map(mask => mask.toString(16)))
      };
    }
    return { labels, bits, full, terms, binary, propagate, search, allDifferent };
  }
  return { model, bitCount };
};
