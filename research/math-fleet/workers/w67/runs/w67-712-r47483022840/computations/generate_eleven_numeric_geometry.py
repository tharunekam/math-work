function emitNumericMapModules(cases) {
  const files = {};
  const pad = n => String(n).padStart(2, "0");
  for (const [stage, c] of cases.entries()) {
    for (let offset = 0; offset < c.maps.length; offset += 8) {
      const module = "ElevenMaps" + pad(stage) + "Part" + pad(offset / 8);
      const namespace = "FleetHelpers.ElevenBroadCases.Check" + stage;
      const lines = [
        "import FleetHelpers.ElevenRegistrationSupport",
        "import FleetHelpers.NumericRegistrationDerive", "",
        "namespace " + namespace,
        "open FleetHelpers.NumericRegistration FleetHelpers.RegistrationBasis",
        "set_option Elab.async false",
        "set_option maxRecDepth 12000",
        "set_option maxHeartbeats 4000000", ""
      ];
      for (const [j, r] of c.maps.slice(offset, offset+8).entries()) {
        const p = "[" + r.permutation.join(",") + "]";
        const record = "⟨" + r.link + "," + r.target + "," + p + "⟩";
        lines.push(
          "theorem row" + (offset+j) + " : RegisteredMap (stage .c" + stage + ") " + record + " := by",
          "  have hp : " + p + ".Perm (List.range " + (c.n+1) + ") := by decide +kernel",
          "  apply reflect _ _ hp (permFn_bijective " + c.n + " _ hp)",
          "  change Coherent " + c.n + " " + c.base + " " + r.link + " " + r.target + " " + p,
          "  decide +kernel", ""
        );
      }
      lines.push("end " + namespace,"");
      files[module] = lines.join("\n");
    }
  }
  return files;
}
if (require.main === module) {
  const fs = require("node:fs"), path = require("node:path");
  const [input, out] = process.argv.slice(2);
  if (!input || !out) throw Error("Usage: node numeric_eleven_maps.cjs dual.json FleetHelpers/");
  fs.mkdirSync(out, { recursive: true });
  for (const [stem, source] of Object.entries(emitNumericMapModules(JSON.parse(fs.readFileSync(input, "utf8")))))
    fs.writeFileSync(path.join(out, stem + ".lean"), source);
}
