import {pathToFileURL} from "node:url";
import {mkdirSync, readFileSync, writeFileSync} from "node:fs";
import {join} from "node:path";
import {createHash} from "node:crypto";
import {checkPiece} from "../check-piece.mjs";

export function renderPhase(primes, plan, certificates, phase, chunkSize = 8) {
  const cutoff=plan.cutoff;
  const namespace = "Fleet687.Exact"+cutoff;
  const files = {}, audit = {};
  const identifier = values => values.join("_");
  const labelOf = values => values.slice(1).join("-");
  const pairs = values => "[" + values.map(([a,b]) => "(" + a + ", " + b + ")").join(", ") + "]";
  const profile = values => pairs(values.map((r,j) => [primes[j],r]).reverse());
  const statement = values => "BlockedFromPrimes spec " + profile(values);
  const nameOf = values => "blocked_" + identifier(values);
  function save(name, imports, body, names) {
    files[name] = ["prelude", ...imports.map(i => "import " + i), "", "namespace " + namespace,
      "", "open Fleet687.Weighted", "", "set_option Elab.async false", "set_option maxRecDepth 100000",
      "set_option maxHeartbeats 0", "", ...body, "", "end " + namespace,
      ...names.map(n => "#print axioms " + namespace + "." + n), ""].join("\n");
    audit[name] = names.map(n => namespace + "." + n);
  }
  function splitBody(values, childNames) {
    const p = primes[values.length];
    if (childNames.length !== p) throw new Error("incomplete residue split");
    let cases = "(fun i : Fin 0 => Fin.elim0 i)";
    for (const name of [...childNames].reverse()) cases = "(Fin.cases " + name + " " + cases + ")";
    return ["theorem " + nameOf(values) + " : " + statement(values) + " :=",
      "  blockedFromPrimes_of_all_residues " + profile(values) + " " + p + " (by decide)",
      "    " + cases, ""];
  }
  save("Spec"+cutoff, ["WeightedCover"], ["def spec : Spec := ⟨[" + primes.join(", ") + "], "+plan.width+", 8⟩"], []);
  const targets = Array.from({length: 11}, (_,r) => [...phase,r]);
  const requirements = targets.map(v => {
    const label = labelOf(v);
    if (plan.representatives.includes(label)) return {label, source:label};
    const t = plan.transports.find(row => row.target === label);
    if (!t) throw new Error("missing phase transport: " + label);
    return t;
  });
  const roots = [];
  for (const label of new Set(requirements.map(t => t.source))) {
    const data = certificates[label];
    if (!data || labelOf(data.profile) !== label) throw new Error("missing certificate: " + label);
    const stem = "P"+cutoff+"_" + identifier(data.profile);
    const leaves = [], joins = [], covered = new Set();
    function visit(node, values) {
      const name = nameOf(values);
      if (covered.has(name)) throw new Error("duplicate decision node");
      covered.add(name);
      if (node.type === "weights") {
        const sample = "weights_" + identifier(values);
        const cap = "caps_" + identifier(values);
        const bounds = primes.slice(values.length).map(p => {
          const columns = Array(p).fill(0);
          for (const [site,w] of node.sites) columns[site % p] += w;
          return [p,Math.max(...columns)];
        });
        leaves.push({name,lines:["private def " + sample + " : Profile := " + pairs(node.sites),
          "private def " + cap + " : Profile := " + pairs(bounds),
          "theorem " + name + " : " + statement(values) + " :=",
          "  blockedFromPrimes_of_leaf (spec := spec) " + profile(values) + " " + sample + " " + cap,
          "    (leafOK_of_bucketOK (spec := spec) " + profile(values) + " " + sample + " " + cap +
            " (by decide +kernel))",""]});
        return name;
      }
      const p = primes[values.length];
      if (node.prime !== p || node.children.length !== p) throw new Error("malformed sequential tree");
      const children = node.children.map((child,r) => visit(child, [...values,r]));
      joins.push({name,lines:splitBody(values,children)});
      return name;
    }
    visit(data.tree, data.profile);
    const pieces = [];
    for (let lo=0; lo<leaves.length; lo+=chunkSize) {
      const block = leaves.slice(lo,lo+chunkSize), file = stem + "_L" + String(lo/chunkSize).padStart(3,"0");
      save(file, ["Spec"+cutoff], block.flatMap(x=>x.lines), block.map(x=>x.name));
      pieces.push(file);
    }
    const root = stem + "_Root";
    save(root, ["Init.Data.Fin.Lemmas",...pieces], joins.flatMap(x=>x.lines), joins.map(x=>x.name));
    roots.push(root);
  }
  const finalRows = [], extra = [];
  for (const t of requirements) {
    if (t.source === (t.target ?? t.label)) continue;
    const src = [0,...t.source.split("-").map(Number)], dst = [0,...t.target.split("-").map(Number)];
    const move = t.sign === 1 ? (t.shift >= 0 ? "n + "+t.shift : "n - "+(-t.shift)) : t.shift+" - n";
    const back = t.sign === 1 ? (t.shift >= 0 ? "r + p - "+t.shift+" % p" : "r + "+(-t.shift)) : t.shift+" + p - r";
    const bind = t.sign === 1 && t.shift < 0 ? "_p" : "p";
    const transfer = "transfer_" + identifier(dst);
    finalRows.push("theorem " + transfer + " : TransportOK spec " + profile(src) + " " + profile(dst),
      "    (fun n => " + move + ") (fun " + bind + " r => " + back + ") = true := by decide +kernel", "",
      "theorem " + nameOf(dst) + " : " + statement(dst) + " :=",
      "  blocked_of_transport " + transfer + " " + nameOf(src),"");
    extra.push(transfer,nameOf(dst));
  }
  finalRows.push(...splitBody(phase, targets.map(nameOf)));
  const final = "Seven"+cutoff+"_" + identifier(phase);
  save(final,["Transport","Init.Data.Fin.Lemmas",...roots],finalRows,[...extra,nameOf(phase)]);
  return {files,audit,final,required_sources:requirements.map(t=>t.source)};
}
if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  const path = process.argv[2];
  if (!path) throw new Error("expected the generated Lean source directory");
  const read = file => readFileSync(new URL("../" + file, import.meta.url));
  const entries = JSON.parse(read("sealed.json")), witness = JSON.parse(read("witness149.json"));
  const certs = {};
  for (const [key, entry] of Object.entries(entries)) {
    const raw = read(entry.file);
    if (createHash("sha256").update(raw).digest("hex") !== entry.sha256) throw new Error("changed certificate " + key);
    const data = JSON.parse(raw);
    checkPiece(data);
    certs[key] = data;
  }
  const phase = process.argv[3] ? process.argv[3].split(",").map(Number) : [0,0,0,0];
  if (phase.length !== 4 || phase[0] !== 0 || phase.some((value,i) => !Number.isInteger(value) || value < 0 || value >= witness.primes[i])) throw new Error("invalid normalized phase");
  const result = renderPhase(witness.primes, JSON.parse(read("plan-eleven.json")), certs, phase);
  mkdirSync(path,{recursive:true});
  const imported = {
    WeightedCover: ["leafOK_of_bucketOK", "blockedFromPrimes_of_leaf", "blockedFromPrimes_of_all_residues"],
    Transport: ["blocked_of_transport"],
  };
  const audit = Object.fromEntries(Object.entries(imported).map(([k,v]) => [k,v.map(t => "Fleet687.Weighted."+t)]));
  for (const [name, lean] of Object.entries(result.files)) {
    writeFileSync(join(path,name + ".lean"),lean);
    audit[name] = result.audit[name];
  }
  writeFileSync(join(path,"modules.txt"),Object.keys(audit).join("\n") + "\n");
  writeFileSync(join(path,"audit.json"),JSON.stringify(audit,null,2) + "\n");
}
