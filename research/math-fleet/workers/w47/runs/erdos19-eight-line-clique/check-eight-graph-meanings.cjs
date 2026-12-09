const fs = require("node:fs");
const path = require("node:path");

const vertices = [0, 1, 2, 3, 4, 5, 6, 7];
const pairs = vertices.flatMap(j => vertices.slice(0, j).map(i => [i, j]));
const colorClasses = {
  matching: [0, 0, 1, 1, 2, 2, 3, 4],
  triangleEdge: [0, 0, 0, 1, 1, 2, 3, 4],
  four: [0, 0, 0, 0, 1, 2, 3, 4]
};

function edge(i, j) {
  const hi = Math.max(i, j);
  return hi * (hi - 1) / 2 + Math.min(i, j);
}

function cycleEdges(v) {
  return v.map((a, i) => edge(a, v[(i + 1) % v.length]));
}

const rimDiagonals = new Set([[0, 2], [0, 3], [1, 3], [1, 4], [2, 4]].map(([a, b]) => edge(a, b)));

function requiredBits(tag, used) {
  const [a, b, c, d, e, f] = used;
  const facts = new Map();
  const addDisjoint = (i, j) => facts.set(edge(i, j), true);
  switch (tag) {
    case "cover":
      for (const [i, j] of pairs) {
        if (!used.includes(i) && !used.includes(j)) facts.set(edge(i, j), false);
      }
      break;
    case "matching":
      [[a, b], [c, d], [e, f]].forEach(([i, j]) => addDisjoint(i, j));
      break;
    case "triangleEdge":
      [[a, b], [b, c], [c, a], [d, e]].forEach(([i, j]) => addDisjoint(i, j));
      break;
    case "four":
      for (const i of used) {
        for (const j of used) if (i < j) addDisjoint(i, j);
      }
      break;
    case "cycle": {
      const requiredDisjoint = new Set(cycleEdges(used));
      for (const [i, j] of pairs) facts.set(edge(i, j), requiredDisjoint.has(edge(i, j)));
      break;
    }
    default:
      throw Error("Unknown graph outcome " + tag);
  }
  return facts;
}

function verifyOutcome(tag, used) {
  const [a, b, c, d, e] = used;
  const rest = vertices.filter(i => !used.includes(i));
  let order = used.concat(rest);
  if (tag === "cover") order = rest.concat(used);
  if (tag === "cycle") order = [a, c, e, b, d].concat(rest);
  if (order.length !== 8 || new Set(order).size !== 8) throw Error("Invalid vertex permutation");

  const facts = requiredBits(tag, used);
  for (const [i, j] of pairs) {
    let wanted;
    if (tag === "cover") {
      if (j < 6) wanted = false;
    } else if (tag === "cycle") {
      wanted = rimDiagonals.has(edge(i, j));
    } else if (colorClasses[tag][i] === colorClasses[tag][j]) {
      wanted = true;
    }
    if (wanted !== undefined && facts.get(edge(order[i], order[j])) !== wanted) {
      throw Error(`Invalid canonical pair ${i},${j} for ${tag} ${used.join(" ")}`);
    }
  }
}

function verifyFile(source) {
  const counts = {};
  const outcomes = new Set();
  const renumberings = new Set();
  let leaves = 0;
  const leafPattern = /\(\.(cover|matching|triangleEdge|four|cycle) ([0-7](?: [0-7])+)\)/g;
  for (const [, tag, args] of source.matchAll(leafPattern)) {
    leaves++;
    const key = tag + " " + args;
    if (outcomes.has(key)) continue;
    outcomes.add(key);
    counts[tag] = (counts[tag] ?? 0) + 1;
    verifyOutcome(tag, args.split(" ").map(Number));
  }
  for (const [, list] of source.matchAll(/\(\.renumber \[([0-7](?:,[0-7])+)\]\)/g)) {
    const order = list.split(",").map(Number);
    if (order.length !== 8 || new Set(order).size !== 8) throw Error("Invalid normalization order");
    for (const [i, j] of pairs) {
      const [u, v] = pairs[edge(i, j)];
      if (edge(order[u], order[v]) !== edge(order[i], order[j])) throw Error("Edge relabeling failed");
    }
    renumberings.add(list);
  }
  return {leaves, distinct: outcomes.size, counts, renumberings: renumberings.size};
}

const expected = JSON.parse(fs.readFileSync(path.join(__dirname, "graph-meanings-replay.json"), "utf8"));
for (const [filename, key] of [["EightGraph", "normalized"], ["AllEightGraphs", "first"]]) {
  const source = fs.readFileSync(path.join(__dirname, filename + ".lean"), "utf8");
  const result = verifyFile(source);
  require("node:assert/strict").deepEqual(result, expected[key]);
  console.log(filename, JSON.stringify(result));
}
