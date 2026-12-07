// Compute rank bounds for any covered interval subject to ordered cap seven.
function prefixRanges(maximumSize) {
  // No viable next point can exceed the number of current unordered pairs.
  const largestSum = 2 * maximumSize * (maximumSize + 1);
  const ordered = new Uint8Array(largestSum + 1);
  const points = new Uint16Array(maximumSize + 1);
  const counts = Array(maximumSize + 1).fill(0);
  const firstMissing = Array(maximumSize + 1).fill(0);
  const largestElement = Array(maximumSize + 1).fill(0);
  const witness = Array(maximumSize + 1).fill(null);

  function extend(size, gap) {
    counts[size]++;
    if (size) largestElement[size] = Math.max(largestElement[size], points[size - 1]);
    while (ordered[gap]) gap++;
    if (gap > firstMissing[size]) {
      firstMissing[size] = gap;
      witness[size] = Array.from(points.slice(0, size));
    }
    if (size === maximumSize) return;

    for (let value = size ? points[size - 1] + 1 : 0; value <= gap; value++) {
      let fits = ordered[2 * value] < 7;
      for (let i = 0; i < size && fits; i++) fits = ordered[value + points[i]] < 6;
      if (!fits) continue;
      for (let i = 0; i < size; i++) ordered[value + points[i]] += 2;
      ordered[2 * value]++;
      points[size] = value;
      extend(size + 1, gap);
      ordered[2 * value]--;
      for (let i = 0; i < size; i++) ordered[value + points[i]] -= 2;
    }
  }

  extend(0, 0);
  return {counts, firstMissing, largestElement, witness};
}

const size = Number(process.argv[2] || 13);
if (!Number.isInteger(size) || size < 1 || size > 25) process.exit(2);
console.log(JSON.stringify(prefixRanges(size), null, 2));
