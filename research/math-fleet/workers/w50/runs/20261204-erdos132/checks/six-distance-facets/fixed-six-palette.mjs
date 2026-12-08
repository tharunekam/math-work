import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

const FIXED_SQUARES = [1, 3, 4, 7, 9, 12];
const SOURCE_BLOB = "62de72515a5fee71d15c97d18b82cf06be9b14d4";

function permutations(values) {
  if (values.length === 0) return [[]];
  return values.flatMap((first, index) => {
    const remaining = values.filter((_, i) => i !== index);
    return permutations(remaining).map(rest => [first, ...rest]);
  });
}

function colourMatrix(order, word) {
  const labels = Array.from({ length: order }, () => Array(order).fill(-1));
  let next = 0;
  for (let i = 0; i < order; i++) {
    for (let j = i + 1; j < order; j++) {
      labels[i][j] = labels[j][i] = Number(word[next++]);
    }
  }
  if (next !== word.length) throw Error("Unexpected word length");
  return labels;
}

// The twice-Gram matrix anchored at site 0 must be positive semidefinite
// of rank at most two. With a positive principal 2-by-2 block B, this is
// equivalent to the vanishing of its entire Schur complement. All operands
// are integers and every determinant term has magnitude below 100,000.
function admitsPlane(labels, assignment) {
  const d = (i, j) => i === j ? 0 : assignment[labels[i][j]];
  const size = labels.length - 1;
  const gram = Array.from({ length: size }, (_, i) =>
    Array.from({ length: size }, (_, j) => d(i+1, 0) + d(j+1, 0) - d(i+1, j+1))
  );
  const a = 0;
  let b = -1, determinant = 0;
  for (let j = 1; j < size; j++) {
    determinant = gram[a][a] * gram[j][j] - gram[a][j] ** 2;
    if (determinant < 0) return false;
    if (determinant > 0) { b = j; break; }
  }
  if (b < 0) {
    return gram.every((row, i) => row.every((value, j) =>
      value * gram[a][a] === gram[i][a] * gram[a][j]
    ));
  }
  return gram.every((row, i) => row.every((value, j) => {
    const aTerm = gram[i][a] * (gram[b][b]*gram[a][j] - gram[a][b]*gram[b][j]);
    const bTerm = gram[i][b] * (gram[a][a]*gram[b][j] - gram[a][b]*gram[a][j]);
    return value * determinant === aTerm + bTerm;
  }));
}

function fourSiteDeterminant([ab, ac, ad, bc, bd, cd]) {
  const x = ab + ac - bc, y = ab + ad - bd, z = ac + ad - cd;
  return 8*ab*ac*ad + 2*x*y*z - 2*ab*z*z - 2*ac*y*y - 2*ad*x*x;
}

function witnessSuite(labels, permutations, allowed) {
  const n = labels.length;
  const positive = new Set(allowed.map(row => row.labels.join(",")));
  const unresolved = new Set(permutations.flatMap((values, i) =>
    positive.has(values.join(",")) ? [] : [i]
  ));
  const candidates = [];
  for (let a = 0; a < n; a++) for (let b = a+1; b < n; b++) {
    for (let c = b+1; c < n; c++) for (let d = c+1; d < n; d++) {
      const pairs = [[a,b],[a,c],[a,d],[b,c],[b,d],[c,d]];
      const colors = pairs.map(([i,j]) => labels[i][j]);
      const excludes = [];
      for (const [index, assignment] of permutations.entries()) {
        const squares = colors.map(c => assignment[c]);
        if (fourSiteDeterminant(squares) !== 0) excludes.push(index);
      }
      if (excludes.length) candidates.push({ sites: [a,b,c,d], colors, excludes });
    }
  }
  const selected = [];
  while (unresolved.size) {
    let winner, score = 0;
    for (const candidate of candidates) {
      const hits = candidate.excludes.filter(i => unresolved.has(i)).length;
      if (hits > score) { winner = candidate; score = hits; }
    }
    if (!winner) throw Error("No four-site witness covers a rejected assignment");
    for (const i of winner.excludes) {
      if (positive.has(permutations[i].join(","))) throw Error("Witness excluded a realization");
      unresolved.delete(i);
    }
    selected.push({ sites: winner.sites, distance_labels: winner.colors, excludes: score });
  }
  return selected;
}

function classify(source) {
  const assignments = permutations(FIXED_SQUARES);
  const rows = [];
  for (const n of [12,13]) {
    const block = source.match(new RegExp("def words"+n+" : List String := \\[([\\s\\S]*?)\\]"))[1];
    const words = [...block.matchAll(/"([0-5]+)"/g)].map(match => match[1]);
    for (const [index, word] of words.entries()) {
      const matrix = colourMatrix(n, word);
      const allowed = assignments.filter(assignment => admitsPlane(matrix, assignment)).map(labels => {
        const counts = FIXED_SQUARES.map(level => [...word].filter(c => labels[Number(c)] === level).length);
        return { labels, counts };
      });
      const witnesses = witnessSuite(matrix, assignments, allowed);
      rows.push({ n, index, word, witnesses, allowed });
    }
  }
  return {
    source_git_blob: SOURCE_BLOB, fixed: FIXED_SQUARES, orders: [12,13],
    color_assignments_checked: rows.length * assignments.length,
    witness_tuple_count: rows.reduce((sum, row) => sum + row.witnesses.length, 0), rows
  };
}

const raw = readFileSync(process.argv[2]);
const actualBlob = createHash("sha1").update(Buffer.from("blob "+raw.length+"\0")).update(raw).digest("hex");
if (actualBlob !== SOURCE_BLOB) throw Error("Unexpected catalogue revision");
console.log(JSON.stringify(classify(raw.toString("utf8")), null, 2));
