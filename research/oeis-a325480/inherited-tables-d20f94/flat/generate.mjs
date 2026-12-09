function buildFlat(source, profile, sha256) {
  const ensure = (condition, message) => { if (!condition) throw new Error(message); };
  const profiles = {coarse: [3, 10, 16], fine: [3, 2, 1]};
  ensure(Object.hasOwn(profiles, profile), "Choose coarse or fine");
  const master = sha256(source);
  ensure(master === "4e420bba41ffc8ff898d75b7e65479129c5b3cb9f91940dacf7c370c9414a16d",
    "Archived authenticator digest differs");
  const files = new Map();
  function add(name, body) {
    ensure(!files.has(name), "Repeated module " + name);
    files.set(name, body);
  }
  const pieceStart = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem fieldAt_0";
  ensure(source.includes(pieceStart), "Missing first field witness");
  let base = source.slice(0, source.indexOf(pieceStart));
  for (const header of ["private def Span ", "private theorem span_batch ", "private theorem span_join ", "private def fieldAt "]) {
    ensure(base.split(header).length === 2, "Unexpected declaration " + header);
    base = base.replace(header, header.slice("private ".length));
  }
  const names = ["Owner36AuditDictionary", "Owner36AuditNormal", "Owner36AuditMask", "Owner36AuditPool",
    "Owner36AuditRanks", "Owner36AuditFunctions", "Owner36AuditData"];
  const starts = [0, ...["def normalDictionary", "def maskDictionary", "def maskPool",
    "end Owner36PerfectInherited", "def actualMask", "theorem actualMask_specs"].map(a => base.indexOf(a)), base.length];
  ensure(starts.every((v, i) => i === 0 || v > starts[i - 1]), "Unexpected section order");
  const tableInventory = {};
  for (let i = 0; i < names.length; i++) {
    const n = names[i], prior = names[i - 1], raw = base.slice(starts[i], starts[i + 1]);
    if (i === 0) { add(n, raw + "end Owner36PerfectInherited\n"); continue; }
    if (i <= 3) {
      const ns = n.slice("Owner36Audit".length) + "Words";
      const words = [], arrays = [];
      const table = raw.replace(/#\[([^\]]*)\]/g, (_, body) => {
        const lexemes = body.split(",").map(s => s.trim()).filter(Boolean);
        ensure(lexemes.every(s => /^0x[0-9a-fA-F]+$/.test(s)), "Unexpected packed numeral");
        const first = words.length;
        words.push(...lexemes);
        arrays.push(lexemes.length);
        return "#[" + lexemes.map((s, j) => ns + ".packedWord" + (first + j)).join(",") + "]";
      });
      const expected = [[101, 201], [108, 216], [1178]][i - 1];
      ensure(String(arrays) === String(expected), "Wrong array boundaries for " + n);
      const literals = [];
      for (let k = 0; k < words.length; k += 24) {
        const module = n + "Literals" + String(k / 24).padStart(2, "0");
        const body = words.slice(k, k + 24).map((word, j) => "def packedWord" + (k + j) + " : Nat := " + word + "\n").join("");
        add(module, "prelude\nimport Init.Prelude\nnamespace Owner36PerfectInherited." + ns + "\n" +
          body + "end Owner36PerfectInherited." + ns + "\n");
        literals.push(module);
      }
      const imports = "import " + prior + "\n" + literals.map(m => "import " + m + "\n").join("");
      tableInventory[ns] = {array_lengths: arrays, words: words.length, literal_modules: literals.length,
        lexeme_sequence_sha256: sha256(words.join("\n") + "\n")};
      if (i === 3) { add(n, imports + "namespace Owner36PerfectInherited\n" + table + "end Owner36PerfectInherited\n"); continue; }
      const landmark = /theorem (\w+_landmarks) : ([^\n]+) := by decide \+kernel\n$/.exec(table);
      ensure(landmark, "Missing landmark conjunction");
      const definitions = n + "Definition";
      add(definitions, imports + "namespace Owner36PerfectInherited\n" + table.slice(0, landmark.index) + "end Owner36PerfectInherited\n");
      const claims = landmark[2].split(" ∧ ");
      ensure(claims.length === 3 && claims.every(x => /^lookup \w+ \d+ = some \d+$/.test(x)), "Unexpected landmark shape");
      const children = claims.map((claim, j) => {
        const module = n + "Landmark" + j, theorem = landmark[1] + "_" + j;
        add(module, "import " + definitions + "\nnamespace Owner36PerfectInherited\ntheorem " + theorem + " : " + claim +
          " := by decide +kernel\nend Owner36PerfectInherited\n");
        return [module, theorem];
      });
      add(n, children.map(([m]) => "import " + m + "\n").join("") + "namespace Owner36PerfectInherited\n" +
        "theorem " + landmark[1] + " : " + landmark[2] + " := by\n" +
        "  constructor\n  · exact " + children[0][1] + "\n  · constructor\n    · exact " + children[1][1] +
        "\n    · exact " + children[2][1] + "\nend Owner36PerfectInherited\n");
    } else if (i === 4) {
      add(n, "import " + prior + raw.slice("end Owner36PerfectInherited".length) + "end Owner36FullChecks\n");
    } else {
      add(n, "import " + prior + "\nnamespace Owner36FullChecks\nopen Owner36PerfectInherited Owner36Mask\n" + raw + "end Owner36FullChecks\n");
    }
  }
  const search = /set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem ((fieldAt|normalLawGood|rowGood)_(\d+)) : Span \2 \3 (\d+) :=\n  span_batch \2 \3 (\d+) \(by decide \+kernel\)\n/g;
  const pieces = {fieldAt: [], normalLawGood: [], rowGood: []};
  for (const match of source.matchAll(search)) {
    const [,name, field, low, high, length] = match;
    ensure(+high - +low === +length, "Witness length differs for " + name);
    pieces[field].push({name, low: +low, high: +high, body: match[0]});
  }
  const join = (xs) => {
    if (xs.length === 1) return xs[0];
    const mid = Math.floor(xs.length / 2);
    return "(span_join " + join(xs.slice(0,mid)) + " " + join(xs.slice(mid)) + ")";
  };
  const blocks = [], sections = [], coverage = {}, witnesses = {};
  const spec = [["fieldAt",58,10], ["normalLawGood",3214,67], ["rowGood",3444,521]];
  for (const [field, total, count] of spec) {
    const defns = pieces[field], group = profiles[profile][sections.length], namesHere = [];
    ensure(defns.length === count && defns[0].low === 0 && defns.at(-1).high === total, "Missing " + field + " witness");
    ensure(defns.every((r,i) => r.high > r.low && (i === 0 || defns[i-1].high === r.low)), "Witnesses overlap or leave a gap");
    coverage[field] = defns.map(r => [r.low, r.high, sha256(r.body)]);
    witnesses[field] = defns.length;
    for (let i = 0; i < defns.length; i += group) {
      const part = defns.slice(i,i+group), sym = field + "Block" + i/group, mod = "Owner36Audit" + sym;
      const header = "import Owner36AuditData\nnamespace Owner36FullChecks\nopen Owner36PerfectInherited Owner36Mask\n";
      add(mod, header + part.map(r => r.body).join("") + "theorem " + sym + " : Span " + field + " " + part[0].low +
        " " + part.at(-1).high + " :=\n  " + join(part.map(r => r.name)) + "\nend Owner36FullChecks\n");
      blocks.push(mod); namesHere.push(sym);
    }
    sections.push(namesHere);
  }
  let final = blocks.map(m => "import " + m + "\n").join("") + "namespace Owner36FullChecks\nopen Owner36PerfectInherited Owner36Mask\n";
  spec.forEach(([field,total],i) => {final += "private theorem " + field + "All : Span " + field + " 0 " + total + " :=\n  " + join(sections[i]) + "\n";});
  const start = "theorem allAuthentic : Authentic packedOracle";
  ensure(source.split(start).length === 2, "Missing authored endpoint");
  final += source.slice(source.indexOf(start)) + "\n#print axioms Owner36FullChecks.allAuthentic\n";
  const endpointHash = {coarse:"7c419e846954cd17d425963b7289359195861336a48de6a85f7016d746b32bfa", fine:"3e16df7020c0b5f4af9ab21a79e317c5b1810e8440e92b4d356d83db75f7e107"};
  ensure(sha256(final) === endpointHash[profile], "Endpoint differs from independently recorded " + profile + " digest");
  add("Owner36AuditComplete", final);
  ensure(files.size === (profile === "coarse" ? 137 : 652), "Unexpected generated module count");
  const plan = {source_sha256:master,source_witnesses:witnesses,module_order:[...files.keys()],
    generated_sha256:Object.fromEntries([...files].map(([m,body]) => [m,sha256(body)]))};
  return {files,plan,coverage,tables:tableInventory};
}

function auditFlat(source, result, sha256) {
  const {files, coverage} = result;
  for (const [kind, start, stop] of [
    ["Normal", "def normalDictionary", "def maskDictionary"], ["Mask", "def maskDictionary", "def maskPool"],
    ["Pool", "def maskPool", "end Owner36PerfectInherited"]]) {
    const prefix = "Owner36Audit" + kind, ns = kind + "Words";
    const original = source.slice(source.indexOf(start), source.indexOf(stop));
    const arrays = text => [...text.matchAll(/#\[([^\]]*)\]/g)].map(m => m[1].split(",").map(t=>t.trim()).filter(Boolean));
    const words = new Map();
    for (const [name, text] of files) {
      if (!name.startsWith(prefix + "Literals")) continue;
      for (const m of text.matchAll(/^def (packedWord\d+) : Nat := (0x[0-9a-fA-F]+)$/gm)) {
        if (words.has(m[1])) throw new Error("Duplicate packed word " + m[1]);
        words.set(m[1],m[2]);
      }
    }
    const decoded = arrays(files.get(prefix + (kind === "Pool" ? "" : "Definition"))).map(row => row.map(key => {
      if (!key.startsWith(ns+".")) throw new Error("Wrong numeral namespace");
      const name = key.slice(ns.length+1), word = words.get(name);
      if (!words.delete(name)) throw new Error("Missing or repeated numeral " + name);
      return word;
    }));
    if (words.size || JSON.stringify(decoded) !== JSON.stringify(arrays(original))) throw new Error("Array replay differs: " + kind);
  }
  const spans=new Map();
  for (const [name, text] of files) {
    if (!/^Owner36Audit(?:fieldAt|normalLawGood|rowGood)Block\d+$/.test(name)) continue;
    const pattern = /^set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem (\w+) : Span (\w+) (\d+) (\d+) :=\n  span_batch \2 \3 \d+ \(by decide \+kernel\)\n/gm;
    for (const m of text.matchAll(pattern)) {
      if (spans.has(m[1]) || !source.includes(m[0])) throw new Error("Missing, altered or duplicate inherited term " + m[1]);
      spans.set(m[1], [+m[3], +m[4], sha256(m[0])]);
    }
  }
  for (const [field, rows] of Object.entries(coverage)) for (const row of rows) {
    const key = field + "_" + row[0];
    if (JSON.stringify(spans.get(key)) !== JSON.stringify(row)) throw new Error("Incorrect span identity " + key);
    spans.delete(key);
  }
  if (spans.size) throw new Error("Unexpected inherited terms");
}

import {createHash} from "node:crypto";
import {readFileSync,writeFileSync,mkdirSync,readdirSync} from "node:fs";
import {join} from "node:path";

const [sourcePath, profile, work, expectedPath] = process.argv.slice(2);
if (!expectedPath || process.argv.length !== 6) throw new Error("Usage: node generate.mjs AUTHENTICATOR coarse|fine EMPTY_DIRECTORY FROZEN_PLAN");
const digest = data => createHash("sha256").update(data).digest("hex");
const bytes = readFileSync(sourcePath);
if (digest(bytes) !== "4e420bba41ffc8ff898d75b7e65479129c5b3cb9f91940dacf7c370c9414a16d") throw new Error("Original source bytes differ");
const source = bytes.toString("utf8"), out = buildFlat(source, profile, digest);
auditFlat(source, out, digest);
const expected = readFileSync(expectedPath);
const canonical = x => JSON.stringify(x,null,2) + "\n";
const plan = canonical(out.plan);
if (!Buffer.from(plan).equals(expected)) throw new Error("Frozen module order or generated source hashes differ");
mkdirSync(work,{recursive:true});
if (readdirSync(work).length) throw new Error("Use an empty output directory");
const dir=join(work,"sources");
mkdirSync(dir);
for (const [name, text] of out.files) {
  const path=join(dir,name+".lean");
  writeFileSync(path,text);
  if (digest(readFileSync(path))!==out.plan.generated_sha256[name]) throw new Error("Source readback differs: "+name);
}
writeFileSync(join(work,"split-plan.json"),plan);
writeFileSync(join(work,"original-coverage.json"),canonical(out.coverage));
writeFileSync(join(work,"packed-words.json"),canonical(out.tables));
console.log(profile + ": " + out.files.size + " frozen source identities and 598 original interval terms passed; plan SHA256 " + digest(plan));
