/* Derive core-only copies of the exact source-preserving packet candidates.
   node render_core.cjs ORIGINAL_PARTITION OUTPUT_DIR SPLITTER
*/
"use strict";

const problem = "Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4";
const fixtures = {
  H1: ["a61d19d6e183b2cb7f3edfce18b7bf60e80e2e4b", "9be5b85f143f6fc1bef8797c5c689a945988c3bea56ae11f4fa7db0c7864e7e3"],
  H2: ["5c3a50dde27f299b33d47486f472affe1c3ed9ed", "c4ddeeb95d664fcca357e5df9614791cf75a3f3059a0f40252a4602a7c11a101"],
  H3: ["3fad193facd5772089fb5b3c594311c0370a845c", "0bfb4af620ec14afd051f120c2fe534212542f191eae76964ce3a6e1a8f11653"],
  H4: ["6314d39c4b26f5d8978b5654046f06e3876430f0", "bba5609de21090fa8d53de3d277fe9b1d62818728465863dc02eeb99c3a38950"]
};
const rootRed = (1n << 108n) | (1n << 110n);
const rootBlue = (1n << 97n) | (1n << 103n) | (1n << 109n) | (1n << 217n);

function ensure(condition, message) {
  if (!condition) throw new Error(message);
}

function extractCore(role, original, candidate) {
  ensure(Object.hasOwn(fixtures, role), "Unknown role");
  const helperStart = candidate.indexOf("private def packetStart");
  const end = candidate.indexOf("\nend OMA.W315FirstRed", helperStart);
  ensure(helperStart >= 0 && end >= 0, "Missing source boundaries");
  let body = candidate.slice(helperStart, end);
  // The color endpoint is already checked in SeedEndpoint and AnchorEquivalence.
  // The numeric modules only need masks, packet decisions, and branch composition.
  const indicesInSource = [...original.matchAll(/private theorem closed(\d+)\b/g)].length;
  let removedFacts = 0, removedGoals = 0;
  body = body.replace(/^private theorem (?:redFacts|blueFacts)\d+\b[\s\S]*?(?=^def blue\d+\b|^section$)/gm,
    () => { removedFacts++; return ""; });
  body = body.replace(/^private theorem goal\d+\b[\s\S]*?(?=^def red\d+\b|(?![\s\S]))/gm,
    () => { removedGoals++; return ""; });
  ensure(removedFacts === indicesInSource * 2 && removedGoals === indicesInSource,
    "Unexpected mask-to-color auxiliary declaration layout");
  ensure(!/private theorem (?:redFacts|blueFacts|goal)\d+\b/.test(body),
    "Unexpected color endpoint in a numeric module");
  let packetCount = 0;
  body = body.replace(/\bchunk (\d+) (0x[0-9a-f]+)/g, (whole, fuel, tape) => {
    packetCount++;
    return "packet_sound " + fuel + " " + tape + " _ (by decide +kernel)";
  });
  const oldCount = [...original.matchAll(/\(chunk (\d+) (0x[0-9a-f]+)\)/g)].length;
  ensure(packetCount === oldCount, "Changed packet count");
  const indices = [...original.matchAll(/private theorem closed(\d+)\b/g)]
    .map(match => Number(match[1]));
  const wrappers = [], declarations = [], profiles = [];
  for (const index of indices) {
    const redMatch = new RegExp("def red" + index + " : Nat := (0x[0-9a-f]+)").exec(original);
    const blueMatch = new RegExp("def blue" + index + " : Nat := (0x[0-9a-f]+)").exec(original);
    ensure(redMatch && blueMatch, "Missing original seed");
    const red = BigInt(redMatch[1]), blue = BigInt(blueMatch[1]);
    const matches = [];
    for (let profile = 0; profile <= 14; profile++) {
      const expectedRed = profile < 14 ? rootRed | (1n << BigInt(56 + 2*profile)) : rootRed;
      let expectedBlue = rootBlue;
      for (let j = 0; j < profile; j++) expectedBlue |= 1n << BigInt(56 + 2*j);
      if (red === expectedRed && blue === expectedBlue) matches.push(profile);
    }
    ensure(matches.length === 1, "Seed does not identify one original first-red profile");
    const name = "OMA.GreenP110Opaque." + role + ".seed" + index;
    declarations.push(name);
    profiles.push({ profile: matches[0], role, index, name,
      red: redMatch[1], blue: blueMatch[1] });
    wrappers.push("theorem seed" + index + " : ClosedState 218 (red" + index +
      ", blue" + index + ") := closed" + index + "\n#print axioms " + name);
  }
  const source = "prelude\nimport FullChecker\n\nnamespace OMA.GreenP110Opaque." + role +
    "\nopen OMA.W315FirstRed\nset_option maxRecDepth 20000\n\n" + body +
    "\n\n" + wrappers.join("\n\n") + "\nend OMA.GreenP110Opaque." + role + "\n";
  return { name: "GreenOpaque" + role, source, profiles,
    expected_declarations: declarations, packet_count: packetCount };
}

function joinProfiles(parts) {
  const profiles = new Map();
  for (const part of parts) {
    for (const row of part.profiles) {
      ensure(!profiles.has(row.profile), "Duplicate first-red profile");
      profiles.set(row.profile, row);
    }
  }
  ensure(profiles.size === 15, "Incomplete fifteen-case partition");
  let proof = profiles.get(14).name;
  for (let profile = 13; profile >= 0; profile--) {
    proof = "(br " + (56 + 2*profile) + " " + profiles.get(profile).name + "\n" + proof + ")";
  }
  const source = "prelude\nimport GreenOpaqueH1\nimport GreenOpaqueH2\nimport GreenOpaqueH3\nimport GreenOpaqueH4\n\n" +
    "namespace OMA.GreenP110Opaque\nopen OMA.W315FirstRed\n\n" +
    "theorem six_anchor_closed : ClosedState 218 (0x" + rootRed.toString(16) +
    ", 0x" + rootBlue.toString(16) + ") :=\n  " + proof +
    "\n\n#print axioms OMA.GreenP110Opaque.six_anchor_closed\nend OMA.GreenP110Opaque\n";
  return { name: "GreenOpaqueEndpoint", source,
    expected_declarations: ["OMA.GreenP110Opaque.six_anchor_closed"],
    profiles: [...profiles.values()].sort((a,b) => a.profile - b.profile) };
}

if (typeof module !== "undefined" && require.main === module) {
  const fs = require("node:fs");
  const path = require("node:path");
  const crypto = require("node:crypto");
  const child = require("node:child_process");
  const inputRoot = path.resolve(process.argv[2]);
  const outputRoot = path.resolve(process.argv[3]);
  const splitter = path.resolve(process.argv[4]);
  const digest = bytes => crypto.createHash("sha256").update(bytes).digest("hex");
  ensure(digest(fs.readFileSync(splitter)) ===
    "a9c797dcfaa2bc574d8e561b8e7fbb6d4cb8e94dac3d83f4da6c5c9af6cd5782",
    "Unexpected source-preserving splitter");
  fs.mkdirSync(outputRoot, { recursive: true });
  const parts = [], records = [];
  for (const role of Object.keys(fixtures)) {
    const inputPath = path.join(inputRoot, "proofs", problem + ".R1." + role + ".lean");
    const input = fs.readFileSync(inputPath);
    const blob = crypto.createHash("sha1")
      .update(Buffer.from("blob " + input.length + "\0")).update(input).digest("hex");
    ensure(blob === fixtures[role][0], "Original source Git object mismatch");
    const candidatePath = path.join(outputRoot, "Candidate" + role + ".lean");
    const auditPath = path.join(outputRoot, "Candidate" + role + ".json");
    child.execFileSync(process.execPath, [splitter, inputPath, candidatePath, auditPath],
      { stdio: "inherit" });
    const candidate = fs.readFileSync(candidatePath);
    ensure(digest(candidate) === fixtures[role][1], "Candidate bytes changed");
    const part = extractCore(role, input.toString("utf8"), candidate.toString("utf8"));
    const outputPath = path.join(outputRoot, part.name + ".lean");
    fs.writeFileSync(outputPath, part.source);
    parts.push(part);
    const { source, ...metadata } = part;
    records.push({ ...metadata, source_blob: blob, source_sha256: digest(input),
      candidate_sha256: digest(candidate), bytes: Buffer.byteLength(source),
      sha256: digest(Buffer.from(source)) });
  }
  const joined = joinProfiles(parts);
  fs.writeFileSync(path.join(outputRoot, joined.name + ".lean"), joined.source);
  const { source, ...metadata } = joined;
  records.push({ ...metadata, bytes: Buffer.byteLength(source),
    sha256: digest(Buffer.from(source)) });
  fs.writeFileSync(path.join(outputRoot, "core-source-manifest.json"), JSON.stringify({
    status: "SOURCE_GENERATED_KERNEL_PENDING",
    full_checker_sha256: "e9d60b27116dbfc9d7f5181152a706fcee109fee98f74cf4ae1f83ec113eb8d5",
    modules: records
  }, null, 2) + "\n");
}
