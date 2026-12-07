// Emit the exact contiguous-rank window table for cap-seven covered prefixes.
function enumerateWindows(maximumSize) {
  const maximumEnd = maximumSize * (maximumSize + 1) / 2;
  const points = new Int16Array(maximumSize);
  const ordered = new Uint8Array(2 * maximumEnd + 1);
  const counts = Array(maximumSize + 1).fill(0);
  const ends = Array(maximumSize + 1).fill(0);
  const exact = Array.from({length: maximumSize + 1}, (_, size) =>
    Array.from({length: size + 1}, () => new Int16Array(maximumEnd + 1).fill(-1)));

  function visit(size, firstGap) {
    counts[size]++;
    if (size) ends[size] = Math.max(ends[size], points[size - 1]);

    // For this complete prefix of the specified size, inspect every pair of
    // ranks bounding a contiguous subsequence. This is intentionally direct.
    const table = exact[size];
    for (let last = 0; last < size; last++) {
      const end = points[last];
      for (let first = 0; first <= last; first++) {
        const row = table[last - first + 1];
        row[end] = Math.max(row[end], points[first]);
      }
    }

    if (size === maximumSize) return;
    while (ordered[firstGap]) firstGap++;
    const firstCandidate = size ? points[size - 1] + 1 : 0;
    for (let candidate = firstCandidate; candidate <= firstGap; candidate++) {
      let fits = ordered[2 * candidate] + 1 <= 7;
      for (let i = 0; i < size && fits; i++) {
        fits = ordered[candidate + points[i]] + 2 <= 7;
      }
      if (!fits) continue;
      for (let i = 0; i < size; i++) ordered[candidate + points[i]] += 2;
      ordered[2 * candidate]++;
      points[size] = candidate;
      visit(size + 1, firstGap);
      ordered[2 * candidate]--;
      for (let i = 0; i < size; i++) ordered[candidate + points[i]] -= 2;
    }
  }

  visit(0, 0);
  const lines = ["size\tlen\tmaximumAllowedEnd\tlargestPossibleStart"];
  for (let size = 1; size <= maximumSize; size++) {
    for (let len = 1; len <= size; len++) {
      let largest = -1;
      for (let end = 0; end <= ends[size]; end++) {
        largest = Math.max(largest, exact[size][len][end]);
        lines.push([size, len, end, largest].join("\t"));
      }
    }
  }
  return {counts, ends, tsv: lines.join("\n") + "\n"};
}

process.stdout.write(enumerateWindows(13).tsv);
