
function makeGeometry(cases) {
  const files = {};
  const ns = "FleetHelpers.ElevenBroadCases";
  const header = [
    "set_option Elab.async false",
    "set_option maxRecDepth 10000",
    "set_option maxHeartbeats 6000000",
  ].join("\n");
  function combos(n, k) {
    const rows = [];
    function extend(min, row) {
      if (row.length === k) { rows.push(row); return; }
      for (let j = min; j < n; j++) extend(j + 1, [...row, j]);
    }
    extend(0, []); return rows;
  }
  function literal(n, k, raw) {
    const mask = BigInt(raw), result = [];
    for (const [i, e] of combos(n, k).entries()) {
      if ((mask >> BigInt(i)) & 1n) result.push("{" + e.join(",") + "}");
    }
    return "{" + result.join(",") + "}";
  }
  const pad = i => String(i).padStart(2, "0");
  const unique = new Map();
  const key = (n, m) => n + "_" + m;
  for (const c of cases) {
    unique.set(key(c.n,c.base), [c.n,c.base]);
    for (const r of c.maps) unique.set(key(c.n+1,r.target),[c.n+1,r.target]);
  }
  const families = Array.from(unique.values());
  const literals = new Map();
  for (let i = 0; i < families.length; i += 5) {
    const mod = "ElevenLiterals" + pad(i/5);
    const lines = ["import FleetHelpers.RegisteredLinkDefs", "", "namespace " + ns + ".Literals",
      "open FleetHelpers.RegisteredLinks", header, ""];
    for (const [n,m] of families.slice(i,i+5)) {
      literals.set(key(n,m), mod);
      lines.push("theorem family_" + key(n,m) + " : family " + n + " " + m + " =",
        "    " + literal(n, 3, m) + " := by decide +kernel", "");
    }
    lines.push("end " + ns + ".Literals", "");
    files[mod] = lines.join("\n");
  }
  files.ElevenRegistrationSupport = [
    "import FleetHelpers.ElevenBroadData", "import FleetHelpers.RegistrationBasis",
    "import FleetHelpers.StageExtension", "", "namespace " + ns,
    "theorem every_nil {α : Type*} {P : α → Prop} : ∀ a ∈ ([] : List α), P a := by simp",
    "theorem every_cons {α : Type*} {P : α → Prop} {a : α} {l : List α}",
    "    (head : P a) (tail : ∀ b ∈ l, P b) : ∀ b ∈ a :: l, P b := by",
    "  intro b hb", "  rcases List.mem_cons.mp hb with rfl | hb",
    "  · exact head", "  · exact tail b hb", "end " + ns, "",
  ].join("\n");
  const registered = [];
  for (const [i,c] of cases.entries()) {
    const chunkNames = [], proofs = [];
    for (let j = 0; j < c.maps.length; j += 8) {
      const mod = "ElevenMaps" + pad(i) + "Part" + pad(j/8);
      const batch = c.maps.slice(j,j+8);
      const deps = new Set([literals.get(key(c.n,c.base))]);
      for (const r of batch) deps.add(literals.get(key(c.n+1,r.target)));
      const lines = ["import FleetHelpers.ElevenRegistrationSupport",
        ...[...deps].sort().map(x => "import FleetHelpers." + x), "",
        "namespace " + ns + ".Check" + i,
        "open FleetHelpers.RegisteredLinks FleetHelpers.MaskFamilies FleetHelpers.RegistrationBasis",
        header, ""];
      for (const [off,r] of batch.entries()) {
        const p = "[" + r.permutation.join(",") + "]";
        const fn = "(permFn " + c.n + " " + p + ")";
        const ix = off+j;
        const term = "⟨" + r.link + "," + r.target + "," + p + "⟩";
        lines.push("private theorem pairs" + ix + " : pairFamily " + c.n + " " + r.link + " =",
          "    " + literal(c.n,2,r.link) + " := by decide +kernel",
          "theorem row" + ix + " : RegisteredMap (stage .c" + i + ") " + term + " := by",
          "  change Function.Bijective " + fn + " ∧ relabel " + fn + " (extend",
          "    (family " + c.n + " " + c.base + ") (pairFamily " + c.n + " " + r.link + ")) =",
          "    family " + (c.n+1) + " " + r.target,
          "  rw [Literals.family_" + key(c.n,c.base) + ", pairs" + ix + ", Literals.family_" + key(c.n+1,r.target) + "]",
          "  decide +kernel", "");
        proofs.push("row" + ix);
      }
      lines.push("end " + ns + ".Check" + i,""); files[mod] = lines.join("\n"); chunkNames.push(mod);
    }
    const mod = "ElevenRegister" + pad(i);
    const all = proofs.reduceRight((cont, v) => "(every_cons " + v + " " + cont + ")", "every_nil");
    const rows = ["import FleetHelpers.RegistrationOrder" + c.n,"import FleetHelpers.ElevenRegistrationSupport",
      ...chunkNames.map(n => "import FleetHelpers." + n), "",
      "namespace " + ns + ".Check" + i,
      "open FleetHelpers.RegistrationBasis FleetHelpers.RegisteredLinks FleetHelpers.StageExtension",
      header, "",
      "theorem aligned : Aligned (stage .c" + i + ") := by decide +kernel",
      "theorem registered : Registered (stage .c" + i + ") :=",
      "  assemble _ Order" + c.n + ".certificate " + all,
      "end " + ns + ".Check" + i, ""];
    files[mod] = rows.join("\n"); registered.push(mod);
  }
  const index = [...registered.map(x => "import FleetHelpers." + x),"","namespace " + ns,
    "open FleetHelpers.RegisteredLinks FleetHelpers.StageExtension", ""];
  for (const [lemma, ty] of [["aligned", "Aligned"], ["registered", "Registered"]]) {
    index.push("theorem " + lemma + " (id : CaseID) : " + ty + " (stage id) := by", "  cases id with");
    for (let i=0;i<cases.length;i++) index.push("  | c" + i + " => exact Check" + i + "." + lemma);
  }
  index.push("end " + ns,""); files.ElevenBroadRegistered = index.join("\n");
  return files;
}
if (require.main === module) {
  const fs = require("node:fs"), path = require("node:path");
  const [input,out] = process.argv.slice(2);
  if (!input || !out) throw Error("Usage: node emit_eleven_geometry.js dual.json FleetHelpers/");
  const files = makeGeometry(JSON.parse(fs.readFileSync(input, "utf8")));
  fs.mkdirSync(out, {recursive: true});
  for (const [id,src] of Object.entries(files)) fs.writeFileSync(path.join(out,id+".lean"),src);
}
