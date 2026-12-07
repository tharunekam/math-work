"use strict";
const fs = require("node:fs");
const path = require("node:path");
const zlib = require("node:zlib");
const crypto = require("node:crypto");

function engine(files, sharedBlock, reference, makeFirstMinors, load, run, mix, check) {
  const stock = {...files, "four-block-certificate.js":sharedBlock};
  // The same numerical tangent may be used by several disjoint parcels.
  stock["tangent.js"] += `
const makeUncached = module.exports.makeTangent;
const tangents = new Map();
module.exports.makeTangent = function(...args) {
  const key = JSON.stringify(args);
  if (!tangents.has(key)) {
    if (tangents.size >= 1200) tangents.clear();
    tangents.set(key, makeUncached(...args));
  }
  return tangents.get(key);
};`;
  const api = load(stock), minor = api.get("./sparse-inner-minors");
  const own = minor.minor, raw = new Map();
  minor.minor = (...args) => {
    const key = JSON.stringify(args);
    if (!raw.has(key)) raw.set(key, own(...args));
    return raw.get(key);
  };
  const references = new Map();
  function enumerate(n, inner) {
    const key = JSON.stringify([n,inner]);
    if (!references.has(key)) {
      const all = makeFirstMinors(n,inner);
      const value = {n,inner,permanent:all.permanent,weights:all.weights,minorCalls:all.first.length+1};
      if (n===29 && inner.join(",")==="0,2,1" && JSON.stringify(value)!==JSON.stringify(reference))
        throw Error("independently regenerated swap occupancies differ");
      references.set(key,value);
    }
    return references.get(key);
  }
  return data => {
    const got = run(data,api,mix,{enumerate},check);
    if (JSON.stringify(got) !== JSON.stringify(data.receipt)) throw Error("parcel verdict differs");
    return got;
  };
}
module.exports = {engine};
if (require.main === module) {
  const dir = path.join(__dirname,"complete-replay");
  const get = name => fs.readFileSync(path.join(dir,name));
  const sha = bytes => crypto.createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex");
  const files = JSON.parse(get("stock-inputs.json")), digests = JSON.parse(get("digests.json"));
  for (const [name,expected] of Object.entries(digests)) if (sha(Buffer.from(files[name])) !== expected) throw Error(name);
  const ref = JSON.parse(get("generator-runtime.json")).reference;
  const make = require("../shared-first-minors/all-first-minors.js").allFirstMinors;
  const verify = engine(files,get("four-block-common-denominator.js").toString(),ref,make,
    require("./complete-replay/loader.js"),require("./complete-replay/verify.cjs").run,
    require("./complete-replay/mix.cjs"),require("./complete-replay/mixed-check.cjs"));
  const manifest = JSON.parse(get("manifest.json")), wanted = new Set(process.argv.slice(2));
  const results = [];
  for (const p of manifest.parcels) {
    if (wanted.size && !wanted.has(p.name)) continue;
    const bytes=get("data/"+p.name+(p.encoding ? ".json.gz.b64":".json.gz"));
    if (bytes.length!==p.bytes || sha(bytes)!==p.sha) throw Error("archive changed "+p.name);
    const gzip=p.encoding ? Buffer.from(bytes.toString("ascii"),"base64") : bytes;
    const got=verify(JSON.parse(zlib.gunzipSync(gzip)));
    results.push({name:p.name,sha:p.sha,...got});
  }
  if (results.length !== (wanted.size || manifest.parcels.length)) throw Error("missing parcel");
  console.log(JSON.stringify(results));
}
