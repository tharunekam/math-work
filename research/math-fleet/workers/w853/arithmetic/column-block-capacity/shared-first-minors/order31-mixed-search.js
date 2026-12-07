"use strict";
const fs = require("node:fs");
const path = require("node:path");
const archive = path.join(__dirname, "../order29/complete-replay");
function evaluate(source, imports = () => {}) {
  const box = {exports:{}};
  new Function("module","require",source)(box, imports);
  return box.exports;
}
function engine(stock, runtime, fastSource, reference, mix, loader) {
  const original = loader(stock);
  const fast = loader({...stock, "four-block-certificate.js":fastSource});
  const natural = original.get("./natural-normalized-21-169.json").rows.find(r => r.order === 31).permanent;
  const cut = mix.makeCut(reference, original.get("./tangent").logBounds, natural);
  const candidate = evaluate(runtime, name => name === "./exact-plane-runtime" ? {cut} : fast.get(name));
  function verify(packet) {
    const result = mix.mixed(packet, original, reference, natural);
    return result;
  }
  function search(prefix, budget) {
    if (!Array.isArray(prefix) || prefix.length === 0 || !(Number.isSafeInteger(budget) && budget >= prefix.length))
      throw Error("invalid prefix or node budget");
    const p = candidate.search(31,prefix[0],budget,30,prefix,original.energy);
    return {p,r:verify(p)};
  }
  return {search,verify};
}
function local() {
  const read = name => fs.readFileSync(path.join(archive,name),"utf8");
  const stock = JSON.parse(read("stock-inputs.json"));
  const runtime = JSON.parse(read("generator-runtime.json")).src["prefix-search-exact-reference.js"];
  const reference = require("./order31-swap12.json");
  const regenerated = require("./all-first-minors.js").allFirstMinors(31,[0,2,1]);
  if (JSON.stringify(regenerated) !== JSON.stringify(reference)) throw Error("swap reference differs");
  return engine(stock, runtime, fs.readFileSync(path.join(__dirname,"four-block-common-denominator.js"),"utf8"),
    reference, require(path.join(archive,"mix.cjs")), require(path.join(archive,"loader.js")));
}
module.exports = {engine};
if (require.main === module) {
  const normal = local(), [mode,arg,budget] = process.argv.slice(2);
  if (mode === "make") console.log(JSON.stringify(normal.search(JSON.parse(arg),Number(budget || 24000))));
  else if (mode === "verify") {
    const data = JSON.parse(fs.readFileSync(arg,"utf8")), actual = normal.verify(data.p);
    if (JSON.stringify(actual) !== JSON.stringify(data.r)) throw Error("archived receipt differs");
    console.log(JSON.stringify(actual));
  } else throw Error("make PREFIX NODE_BUDGET or verify PACKET.json");
}
