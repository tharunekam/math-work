import { createHash } from "node:crypto";
import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { gunzipSync } from "node:zlib";
import { join } from "node:path";
import { allOldColors, availableFuture } from "../survivor-subtree-pruning/completion-palette.mjs";

if (process.argv.length !== 6) throw Error("usage: node make-next.mjs ORIGINAL PREVIOUS.json RANK OUT");
const [original, input, rankText, out] = process.argv.slice(2);
const rank = Number(rankText);
if (!Number.isInteger(rank) || rank < 8 || rank > 9) throw Error("expected the eighth or ninth layer");
const bytes = readFileSync(original);
const gitHash = createHash("sha1").update("blob " + bytes.length + "\0").update(bytes).digest("hex");
if (gitHash !== "142afa1a4321b48c4c8416ea3bedc087cf9ecc78") throw Error("unexpected original source");
const before = bytes.toString("utf8").split("function complete(blocks) {")[0].replace(/^import.*$/m, "");
const substitutions = [
  ["let witness = null;", "let witness = null; let selectedOrder = null;"],
  ["witness = tuple.map(", "selectedOrder = tuple.map(i => blocks[i]); witness = tuple.map("],
  ["return [best, witness];", "return [best, witness, selectedOrder];"],
];
let code = before;
for (const [a, b] of substitutions) {
  if (code.split(a).length !== 2) throw Error("upstream traversal changed");
  code = code.replace(a, b);
}
const {canonical, extensions} = Function(code + "\nreturn {canonical,extensions};")();
const inputBytes = readFileSync(input);
const full = JSON.parse(inputBytes.toString("utf8")).models;
if (!full.every(p => p.length === rank - 1)) throw Error("wrong predecessor rank");
const routing = [], active = [];
for (const p of full) {
  const {limit} = availableFuture(p);
  let found;
  allOldColors(p, (colors, k) => {
    if (k + limit > 5) return false;
    found = {colors: k, code: colors.reduce((n, c, i) => n + c * 8**i, 0)};
    return true;
  });
  if (found) routing.push(found);
  else {routing.push({active: active.length}); active.push(p);}
}
const next = new Map(), parents = [];
let edges = 0;
for (const p of active) {
  const es = [];
  for (const child of extensions(p)) {
    const [key, model, rowOrder] = canonical(child);
    if (next.has(key) && next.get(key).join(",") !== model.join(",")) throw Error("ambiguous representative");
    next.set(key, model);es.push([child.at(-1), rowOrder]);edges++;
  }
  parents.push([p, es]);
}
mkdirSync(out, {recursive: true});
const digest = b => createHash("sha256").update(b).digest("hex");
const ordered = collection => collection.map(row => row.join(" ")).join("\n")+"\n";
const summary = {rank, priorModels:full.length, cut:full.length-active.length, active:active.length,
                 models:next.size, extensionWitnesses:edges,
                 originalInputSha256:digest(inputBytes), orderedOldSha256:digest(ordered(full)),
                 orderedChildrenSha256:digest(ordered([...next.values()]))};
writeFileSync(join(out,"filter-"+(rank-1)+".json"),JSON.stringify({full,active,routing}));
writeFileSync(join(out,"rank-"+rank+".json"),JSON.stringify({parents,models:[...next.values()]}));
writeFileSync(join(out,"generation-"+rank+".json"),JSON.stringify(summary,null,2)+"\n");
console.log(JSON.stringify(summary));
