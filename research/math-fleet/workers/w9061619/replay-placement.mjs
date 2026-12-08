// Check each ordered word of at most four cell residues on the smallest square.
function checkPlacements() {
  function place(r, c, j) {
    if (j === 0) return [6 + r, c];
    if (j === 1) return [r, 6 + c];
    if (j === 2) return [6 + r, 6 + c];
    if (c < 5) return [6 + r, 12 + c];
    if (r < 5) return [12 + r, 6 + c];
    return [r, c];
  }
  function axis(r, c, i) {
    return (c % 2 ? -1 : 1) * (Number(r % 3 === i) - Number(r % 3 === 2));
  }
  function signature(r, c) {
    return [axis(r, c, 0), axis(r, c, 1), axis(c, r, 0), axis(c, r, 1)];
  }

  const slots = Array.from({length: 4}, (_, j) =>
    Array.from({length: 36}, (_, label) => {
      const r = Math.floor(label / 6), c = label % 6;
      const [x, y] = place(r, c, j);
      if (x >= 17 || y >= 17 || x % 6 !== r || y % 6 !== c ||
          !((x >= 4 && x + 4 < 17) || (y >= 4 && y + 4 < 17))) {
        throw Error("Invalid physical representative");
      }
      return {cell: 17 * x + y, score: signature(x, y)};
    }));
  const table = [];
  for (let h = 0; h <= 4; h++) {
    const signatures = new Set();
    const words = 36 ** h;
    for (let word = 0; word < words; word++) {
      const cells = [];
      const total = [0, 0, 0, 0];
      let value = word;
      for (let j = 0; j < h; j++) {
        const {cell, score} = slots[j][value % 36];
        if (cells.includes(cell)) throw Error("Duplicate physical cell");
        cells.push(cell);
        for (let t = 0; t < 4; t++) total[t] += score[t];
        value = Math.floor(value / 36);
      }
      signatures.add(total.join(","));
    }
    const admissible = [];
    for (let x = -h; x <= h; x++) for (let y = -h; y <= h; y++) {
      if (Math.abs(x - y) <= h && (h !== 1 || x !== 0 || y !== 0)) admissible.push([x, y]);
    }
    if (signatures.size !== admissible.length ** 2) throw Error("Extra physical signatures");
    for (const a of admissible) for (const b of admissible) {
      if (!signatures.has([...a, ...b].join(","))) throw Error("Missing physical signature");
    }
    table.push({residual_holes: h, ordered_residue_words: words, distinct_signatures: signatures.size});
  }
  return {board: 17, representatives: 144, total_words: table.reduce((n, r) => n + r.ordered_residue_words, 0), table};
}
console.log(JSON.stringify(checkPlacements(), null, 2));
