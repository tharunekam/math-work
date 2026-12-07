"use strict";

function flattenForward(template, sources, compact) {
  const parity="namespace OMA.Erdos142Parity45", solution="open OMA.Erdos142Physical.FourTermInterval OMA.Erdos142Physical.FourAP90 in\ntheorem OMA.solution";
  if(template.indexOf(parity)<0||template.indexOf(solution)<0) throw Error("canonical bridge markers missing");
  let prefix=template.slice(0,template.indexOf(parity));
  const defs=[/\/-- No nonconstant four-term progression[\s\S]*?chosen \(a\+3\*d\) = true → False\n/,/def count \(chosen : Nat → Bool\) \(i : Nat\) : Nat → Nat\n  \| 0 => 0\n  \| left\+1 => \(if chosen i then 1 else 0\) \+ count chosen \(i\+1\) left\n/];
  for (const pattern of defs) {
    const physical=prefix.match(pattern), initial=sources.IntervalSearch.match(pattern);
    if(!physical||!initial||physical[0]!==initial[0]) throw Error("nonidentical shared definition");
  }
  const order=[],visited=new Set();
  function visit(name) {
    if(name==="Std"||visited.has(name)) return;
    if(!sources[name]) throw Error("missing "+name);
    for(const row of sources[name].matchAll(/^import (\w+)$/gm)) visit(row[1]);
    visited.add(name);
    order.push(name);
  }
  visit("ForwardCap45");
  const bodies=[];
  for(const name of order){
    let body=sources[name].replace(/^import [^\n]+\n/gm,"").replace(/^#print axioms [^\n]+\n/gm,"");
    if(name==="IntervalSearch") for(const pattern of defs) body=body.replace(pattern,"");
    if(name==="ForwardCappedSearch") body+="\nabbrev forward := FourTermInterval.ForwardCapped.Rule.forward\n";
    if(/^ForwardCap\d/.test(name)){
      body=body.replaceAll("ForwardCapped.Rule.forward","forward");
      body=body.replace(/^set_option (maxHeartbeats 0|maxRecDepth 65536)\n/gm,"");
      const selector=compact?/^((?:private )?theorem (?:rejected(?:Leaf\d+)?|fastCap_values)\b[^\n]*)/gm:/^((?:private )?(?:theorem|def) [^\n]*)/gm;
      body=body.replace(selector,"set_option maxHeartbeats 0 in\nset_option maxRecDepth 65536 in\n$1");
    }
    bodies.push(body.trim());
  }
  prefix=prefix.replace(/\/-!\nA fixed parity[\s\S]+?-\/\n\n/,"/-!\nThe two half-interval capacities follow from the verified search on 45 sites. Cached progression implications and exact suffix capacities reduce the bound to ordinary kernel decisions.\n-/\n\n");
  const footer=template.slice(template.indexOf(solution)).replace("OMA.Erdos142Parity45.upper45","OMA.Erdos142Physical.FourTermInterval.Capped.ForwardCap45.upper_bound");
  return {source:prefix+"namespace OMA.Erdos142Physical\n\n"+bodies.join("\n\n")+"\n\nend OMA.Erdos142Physical\n\n"+footer,order};
}

const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const [restored, receiptFile, templateFile, outputFile] = process.argv.slice(2);
if (!outputFile) throw new Error("expected source directory, original receipt, template, output");
const receipt = JSON.parse(fs.readFileSync(receiptFile, "utf8"));
const sha256 = bytes => crypto.createHash("sha256").update(bytes).digest("hex");
const sources = {};
for (const [filename, expected] of Object.entries(receipt.sources)) {
  const data = fs.readFileSync(path.join(restored, filename));
  if (sha256(data) !== expected) throw new Error("source mismatch: "+filename);
  sources[filename.slice(0, -5)] = data.toString("utf8");
}
const templateBytes = fs.readFileSync(templateFile);
if (sha256(templateBytes) !== "ebf34db36661816086a4387f9f98a231033de445d0135d91761096ae5469c25e")
  throw new Error("unexpected Finset bridge template");
const result = flattenForward(templateBytes.toString("utf8"), sources, false);
const bytes = Buffer.from(result.source, "utf8");
if (result.order.length !== 181 || bytes.length !== 516577 ||
    sha256(bytes) !== "493790a0e4cd0b5ae238dcf567aa7b22dd6b0f63426f44e4689ebffdbadb2393")
  throw new Error("unexpected transformed source");
fs.writeFileSync(outputFile, bytes);
process.stdout.write(JSON.stringify({original_source_files: Object.keys(sources).length,
  closure: result.order, bytes: bytes.length, sha256: sha256(bytes)}, null, 2) + "\n");
