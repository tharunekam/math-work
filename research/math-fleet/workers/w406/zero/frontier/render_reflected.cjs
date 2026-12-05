"use strict";
const fs = require("node:fs");
const path = require("node:path");
const {loadEvidence} = require("./replay_frontier.cjs");
const {priceAt} = require("./retune_roots.cjs");
const {makeAdaptiveChecker, coverPrices} = require("./render_adaptive.cjs");

function renderRoot(engine, root, index, limit, save) {
  const rootName = "Boundary" + String(index).padStart(4, "0");
  const group = "MathFleet.W406.Certified";
  let modules = 0, nodes = 0, terminal = 0;
  function materialize(piece) {
    const moduleName = rootName + "Chunk" + String(modules++).padStart(5, "0");
    const deps = [];
    function encode(node) {
      if (node.module) {
        const id = deps.length;
        deps.push(node.module);
        return ".cut " + id;
      }
      if (node.terminal) return ".base";
      const p = node.price;
      const h = BigInt(p.H), scale = BigInt(p.M);
      if (scale !== 1n << 112n) throw Error("unexpected price denominator");
      const floor = (2n * scale + h - 2n) / (h - 1n);
      const extra = p.a.map(cost => BigInt(cost) - floor);
      if (extra.some(x => x < 0n)) throw Error("negative price increment");
      const price = [p.z, p.H, "112", "[" + extra.join(",") + "]"].join(" ");
      return node.children.length ?
        ".node " + price + " [" + node.children.map(encode).join(",\n  ") + "]" :
        ".leaf " + price;
    }
    const cert = encode(piece);
    const state = [piece.state.level, piece.state.b, piece.state.D, "[" + piece.state.X.join(",") + "]"].join(", ");
    const lines = [...new Set(["import MathFleet.W114.ZeroThree", ...deps.map(d => "import " + group + "." + d)])];
    lines.push("namespace " + group, "open MathFleet.W114.ZeroThree", "namespace " + moduleName,
      "private def start : State := (" + state + ")",
      "private def cuts : List VerifiedCut := [" + deps.map(d => d + ".checked").join(",") + "]",
      "set_option maxRecDepth 131072 in", "private def tree : Cert := " + cert,
      "set_option maxRecDepth 131072 in", "set_option maxHeartbeats 120000000 in",
      "private theorem accepts : checkTree (cuts.map VerifiedCut.state) start.1 start.2.1 start.2.2.1 start.2.2.2 tree = true := by",
      "  decide +kernel",
      "def checked : VerifiedCut := verifyCut start cuts tree accepts",
      "end " + moduleName, "end " + group);
    save(moduleName, lines);
    return {module:moduleName, size:0};
  }

  function visit(state) {
    const result = engine.choices(state);
    if (state.level <= 0 || !result) throw Error("unproved state at " + JSON.stringify(state));
    nodes++;
    if (result.terminal) { terminal++; return {state, terminal:true, size:1}; }
    const children = result.children.map(visit);
    let size = 1 + children.reduce((n, child) => n + child.size, 0);
    while (size > limit) {
      let largest = 0;
      for (let j = 1; j < children.length; j++) if (children[j].size > children[largest].size) largest = j;
      size -= children[largest].size;
      children[largest] = materialize(children[largest]);
    }
    return {state, size, price:result.p, children};
  }

  const final = materialize(visit(root)).module;
  const type = [root.level, root.b, root.D, "[" + root.X.join(",") + "]"].join(" ");
  save(rootName, ["import " + group + "." + final, "namespace " + group,
    "open MathFleet.W114.ZeroThree", "theorem " + rootName + " : Valid " + type + " := " + final + ".checked.proof",
    "#print axioms " + rootName, "end " + group]);
  return {index, nodes, terminal, modules, root:rootName};
}

function generate(repository, output, indices, limit) {
  const {rows, checker} = loadEvidence(repository);
  const engine = makeAdaptiveChecker(checker, priceAt, coverPrices);
  const dir = path.join(output, "MathFleet/W406/Certified");
  fs.mkdirSync(dir, {recursive:true});
  const save = (name, lines) => fs.writeFileSync(path.join(dir, name + ".lean"), lines.join("\n") + "\n");
  return indices.map(index => {
    if (!rows[index]) throw Error("unknown original boundary root");
    return renderRoot(engine, rows[index].state, index, limit, save);
  });
}
module.exports = {renderRoot, generate};
if (require.main === module) {
  if (process.argv.length !== 6) throw Error("usage: node render_reflected.cjs REPO OUT ROOTS COMPACT_ROWS");
  const indices = process.argv[4].split(",").map(Number), limit = Number(process.argv[5]);
  if (!indices.every(Number.isSafeInteger) || !Number.isSafeInteger(limit) || limit < 2) throw Error("invalid range");
  console.log(JSON.stringify(generate(process.argv[2], process.argv[3], indices, limit), null, 2));
}
