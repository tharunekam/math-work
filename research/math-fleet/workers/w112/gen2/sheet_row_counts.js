function verifyRowCounts() {
  function popcount(mask) {
    let count = 0;
    for (let t = mask; t; t &= t - 1) count++;
    return count;
  }
  function choose(n, k) {
    if (k < 0 || n < k) return 0;
    let value = 1;
    for (let i = 1; i <= k; i++) value = value * (n - i + 1) / i;
    return value;
  }
  const records = [];
  for (let vertices = 2; vertices <= 6; vertices++) {
    const ground = (1 << vertices) - 1;
    let cases = 0, positive = 0, equalOldParts = 0;
    for (let n = 1; n <= vertices; n++) {
      const templates = [];
      for (let fixed = 0; fixed <= ground; fixed++) {
        const loans = n - popcount(fixed);
        if (loans < 0) continue;
        for (let list = 0; list <= ground; list++) {
          if ((list & fixed) || popcount(list) < loans) continue;
          const images = new Set();
          for (let x = list;; x = (x - 1) & list) {
            if (popcount(x) === loans) images.add(fixed | x);
            if (!x) break;
          }
          if (images.size !== choose(popcount(list), loans)) throw Error("row distribution");
          templates.push({fixed, list, images});
        }
      }
      for (const first of templates) for (const second of templates) {
        const S = first.fixed, T = second.fixed, U = S | T;
        let predicted = 0;
        if (!((T & ~S) & ~first.list) && !((S & ~T) & ~second.list)) {
          predicted = choose(popcount(first.list & second.list & ~U), n - popcount(U));
        }
        let actual = 0;
        for (const r of first.images) if (second.images.has(r)) actual++;
        if (predicted !== actual) throw Error("unequal image counts");
        cases++;
        if (actual > 0) positive++;
        if (S === T) equalOldParts++;
      }
    }
    records.push({vertices, ordered_pairs: cases, positive, equal_old_parts: equalOldParts});
  }
  return records;
}

console.log(JSON.stringify(verifyRowCounts(), null, 2));
