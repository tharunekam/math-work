function check59() {
  function* partitions(total, floor, prefix) {
    if (total === 0) { yield prefix; return; }
    for (let value = floor; value <= total; value++) {
      if (total !== value && total - value < value) continue;
      yield* partitions(total - value, value, [...prefix, value]);
    }
  }
  function rowFits(lengths, index) {
    const a = lengths[index];
    const memo = new Map();
    function visit(j, remainingDegree, remainingMoment) {
      if (remainingDegree < 0 || remainingMoment < 0) return false;
      if (j === lengths.length) return remainingDegree === 0 && remainingMoment === 0;
      const key = [j, remainingDegree, remainingMoment].join(",");
      if (memo.has(key)) return memo.get(key);
      const b = lengths[j];
      for (let x = 0; x <= Math.min(remainingDegree, b - Number(index === j)); x++) {
        if ((a * x) % b !== 0) continue;
        const y = (a * x) / b;
        if (x > 1 && b % a !== 0) continue;
        if (y > 1 && a % b !== 0) continue;
        if (j === index && a % 2 === 1 && (x % 2 === 1 || x > 2)) continue;
        if (visit(j + 1, remainingDegree - x, remainingMoment - x * y)) {
          memo.set(key, true);
          return true;
        }
      }
      memo.set(key, false);
      return false;
    }
    return visit(0, 8, a + 5);
  }
  let total = 0;
  const survivors = [];
  for (const lengths of partitions(59, 3, [])) {
    total++;
    if (lengths.every((a, i) => (i > 0 && a === lengths[i-1]) || rowFits(lengths, i)))
      survivors.push(lengths);
  }
  if (total !== 29269 || survivors.length !== 0) throw new Error("unexpected result");
  return {partitions:total, survivors};
}
console.log(JSON.stringify(check59(), null, 2));
