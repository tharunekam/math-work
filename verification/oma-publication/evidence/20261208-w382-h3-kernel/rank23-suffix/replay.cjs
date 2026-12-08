const fs = require("node:fs");
const path = require("node:path");
const {fastEnumerateHalf} = require("../rank22-cores/enumerate-free-halves.cjs");
const {exactE142Continuation, crossFilterWitness, splitSubsets} = require("../candidate-geometry.cjs");
const [file] = fs.readdirSync(path.join(__dirname, "proofs"));
const input = fs.readFileSync(path.join(__dirname, "proofs", file), "utf8");
const caps = JSON.parse(fs.readFileSync(path.join(__dirname, "../integral-cover/interval-capacities-through-45.json"), "utf8")).rows.map(row => row.cap);
const words = [];
fastEnumerateHalf(45, 23, caps, w => words.push(w));
const front = splitSubsets(22, 9, 13), suffix = splitSubsets(23, 10, 14);
const check = exactE142Continuation(input, 17), left = [], right = {};
if (check(0).ok) throw Error("negative control accepted");
for (let k=10; k<=14; k++) left.push(crossFilterWitness(k, front[23-k], suffix[k], words));
for (const word of words) {
  const k = Math.floor(word/2**22).toString(2).replaceAll("0","").length;
  const r = right[k] || {boards: 0, states: 0};
  const v = check(word);
  if (!v.ok) throw Error("failed rank-23 board " + word);
  r.boards++; r.states += v.states; right[k] = r;
}
console.log(JSON.stringify({left, right}, null, 2));
