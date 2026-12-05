import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function matches(representative, measured, edgePermutation) {
  for (let a = 0; a < 78; a++) {
    for (let b = 0; b < a; b++) {
      const before = representative[a] === representative[b];
      const after = measured[edgePermutation[a]] === measured[edgePermutation[b]];
      if (before !== after) return false;
    }
  }
  return true;
}

function audit(tables) {
  const edges = [];
  const position = Array.from({length: 13}, () => Array(13).fill(-1));
  for (let i = 0; i < 13; i++) {
    for (let j = i + 1; j < 13; j++) {
      position[i][j] = position[j][i] = edges.length;
      edges.push([i, j]);
    }
  }
  const permutations = [
    Array.from({length: 13}, (_, i) => 12 - i),
    Array.from({length: 13}, (_, i) => (5 * i + 3) % 13),
    [7, 2, 10, 9, 1, 4, 11, 6, 0, 3, 12, 5, 8]
  ];
  const edgePermutations = permutations.map(permutation => {
    const induced = edges.map(([a,b]) => position[permutation[a]][permutation[b]]);
    if (new Set(induced).size !== 78) throw Error('Nonbijective edge permutation');
    return induced;
  });
  const observed = {
    words: 0, registrations: 0, edge_equality_comparisons: 0,
    negative_controls_rejected: 0, palettes: {}, rare_counts: {}, failures: 0
  };
  const seen = new Set();
  for (const table of tables) {
    const lines = table.trimEnd().split(/\r?\n/);
    const header = lines.shift().split('\t');
    const colorColumn = header.indexOf('colours');
    const wordColumn = header.indexOf('word_base8_le');
    if (colorColumn < 0 || wordColumn < 0) throw Error('Missing table fields');
    for (const line of lines) {
      const record = line.split('\t');
      const palette = Number(record[colorColumn]);
      const wordText = record[wordColumn];
      if (seen.has(wordText)) throw Error('Duplicated upper triangle');
      seen.add(wordText);
      let word = BigInt(wordText);
      const labels = [];
      const counts = Array(palette).fill(0);
      for (const _edge of edges) {
        const digit = Number(word & 7n);
        word >>= 3n;
        if (digit >= palette) throw Error('Octal digit outside palette');
        labels.push(digit);
        counts[digit]++;
      }
      if (word !== 0n || counts.some(count => count === 0)) {
        throw Error('Invalid upper triangle');
      }
      const isRare = count => count > 0 && count <= 13;
      const rare = counts.filter(isRare).length;
      if (rare < 3) throw Error('Fewer than three rare classes');
      observed.words++;
      observed.palettes[palette] = (observed.palettes[palette] ?? 0) + 1;
      observed.rare_counts[rare] = (observed.rare_counts[rare] ?? 0) + 1;
      for (const [index, edgePermutation] of edgePermutations.entries()) {
        const measured = Array(78);
        const measuredCounts = Array(palette).fill(0);
        for (let edge = 0; edge < edges.length; edge++) {
          const color = (palette - 1 - labels[edge] + index) % palette;
          measured[edgePermutation[edge]] = color;
          measuredCounts[color]++;
        }
        if (!matches(labels, measured, edgePermutation) ||
            measuredCounts.filter(isRare).length !== rare) {
          throw Error('Incorrect equality pattern after relabeling');
        }
        observed.registrations++;
        observed.edge_equality_comparisons += 78 * 77 / 2;
        const changed = edgePermutation[(observed.words + index) % 78];
        measured[changed] = (measured[changed] + 1) % palette;
        if (matches(labels, measured, edgePermutation)) {
          throw Error('A changed edge digit escaped the equality check');
        }
        observed.negative_controls_rejected++;
      }
    }
  }
  if (observed.words !== 10099 || observed.palettes[6] !== 50 || observed.palettes[7] !== 10049) {
    throw Error('Wrong census population');
  }
  return observed;
}

const expected=["b1ee009fc18680ba71e306702ca772702cd0d30d","9fa2239d696d5e508e6769440e74e196bbe4259b","9279f2628c24d23d37f21caef9ac54d40c1644aa","73cb08903587f97f6841ea03c31fcba970c86008","849d3c46a95b87a1a07993a8dd595ffc42c94bd8"];
const tables=expected.map((blob,i)=>{
  const raw=readFileSync(new URL('../receipts/thirteen-ten-core-words/ten-core-'+i+'.tsv',import.meta.url));
  const got=createHash('sha1').update('blob '+raw.length+'\0').update(raw).digest('hex');
  if(got!==blob)throw Error('Changed input '+i+': '+got);
  return raw.toString('utf8');
});
console.log(JSON.stringify(audit(tables),null,2));
