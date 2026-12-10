/* Conditional fallback for SunDigitArithmeticDataA62e, sess-20261210-0100-a62e.
 * Usage: node split-arithmetic.cjs ORIGINAL.lean SunPeelingCertificateA639.lean [1..6] [--emit NEW_DIRECTORY]
 * Default prints a plan only. Never overwrite the frozen source or an existing directory.
 * Exact input identity and reversible section splitting only. No Lean acceptance is claimed.
 */
"use strict";
const segmentedBlob = "09101aa13e5d37848fab19cbea9d0891da3985f8";
const segmentedDigest = "83ecec5a42e9cb427129037266aae3db8a3a0e3c43fe53e83e9220d6d78c0de6";
const certificateBlob = "31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f";
const certificateDigest = "681e6d4466e6f95a64dd4d72385cd639d5ccdef83c27c7461e306244f8440686";
const verifiedPrefixDigest = "79f5cca71033b5609967ce1abbdfbd40b73d8b6827b380301bfd74a956660d1a";
function verify(ok, message) { if (!ok) throw new Error(message); }
function sha256(text) { return require("node:crypto").createHash("sha256").update(text, "utf8").digest("hex"); }

function splitCandidate(segmented, certificate, size = 5) {
  verify(sha256(segmented) === segmentedDigest, "Require exact original 09101aa... bytes");
  verify(sha256(certificate) === certificateDigest, "Require exact upstream 31e34db... bytes");
  verify(Number.isInteger(size) && size >= 1 && size <= 6, "Choose an integer block count in 1..6");
  const namespace = "SunDigitArithmeticDataA62e";
  const guardMod = "SunDigitArithmeticGuardsA62e";
  const stateMod = "SunDigitArithmeticStatesA62e";
  const close = "end " + namespace + "\n";
  const open = "\nnamespace " + namespace + "\n\nopen SunPeelingCertificateA639\n\n";
  const flags = "set_option maxRecDepth 40000 in\nset_option maxHeartbeats 100000000 in\n";
  const atStates = segmented.indexOf("/- Exact arithmetic states at");
  const atBlocks = segmented.indexOf(flags + "private theorem arithmetic_chunk0_verified");
  const atEnd = segmented.indexOf("/-- The unchanged terminal arithmetic guard is checked once. -/");
  verify(0 < atStates && atStates < atBlocks && atBlocks < atEnd, "Bad section boundaries");
  const generic = segmented.slice(0, atStates);
  const data = segmented.slice(atStates, atBlocks).replace(/^private def /gm, "def ");
  const chunks = segmented.slice(atBlocks, atEnd).split(flags);
  verify(chunks.shift() === "" && chunks.length === 29, "Expected 29 chunk proofs");
  const proofs = chunks.map((s,i) => {
    verify(s.startsWith("private theorem arithmetic_chunk" + i + "_verified :\n") &&
      s.endsWith("  decide +kernel\n\n"), "Unexpected block proof " + i);
    return flags + s.slice("private ".length);
  });
  const terminal = segmented.slice(atEnd);
  verify((data.match(/^def /gm) || []).length === 85, "Wrong state census");
  verify(sha256(generic + close) === verifiedPrefixDigest, "Bad compiled-prefix identity");
  const files = [];
  function add(name, role, body, imports, interval = null) {
    const source = imports === null ? body : imports.map(m => "import " + m + "\n").join("") + open + body;
    files.push({name, path:name + ".lean", role, interval, source,
      imports:[...source.matchAll(/^import (\S+)$/gm)].map(m => m[1]),
      public_theorems:[...source.matchAll(/^theorem (\S+)/gm)].map(m => namespace + "." + m[1]),
      sha256:sha256(source), utf8_bytes:unescape(encodeURIComponent(source)).length});
  }
  add(guardMod, "checker and composition", generic + close, null);
  add(stateMod, "boundary and schedule literals", data + close, [guardMod]);
  const groups = [];
  for (let i=0; i<29; i+=size) {
    const next = Math.min(i+size, 29);
    const name = "SunDigitArithmeticBlock" + String(i).padStart(2,"0") + "A62e";
    add(name, "kernel block proofs", proofs.slice(i,next).join("") + close, [stateMod], [i,next-1]);
    groups.push(name);
  }
  add(namespace, "terminal evaluation and original assembly", terminal, groups);
  const names = files.flatMap(f => f.public_theorems);
  verify(names.length === 36 && new Set(names).size === 36, "Theorem inventory");
  verify(files[0].public_theorems.length === 5 &&
    files[files.length - 1].public_theorems.length === 2, "Public theorem locations");
  const payload = (f, last=false) => {
    const start = f.source.indexOf(open);
    verify(start >= 0 && f.source.endsWith(close), "Bad module wrapper");
    return f.source.slice(start+open.length, last ? undefined : -close.length);
  };
  const restored = files[0].source.slice(0,-close.length)
    + payload(files[1]).replace(/^def /gm,"private def ")
    + files.slice(2,-1).map(f=>payload(f).replace(/^theorem /gm,"private theorem ")).join("")
    + payload(files[files.length-1], true);
  verify(restored === segmented, "Reconstruction byte mismatch");
  return {files, manifest:{
    status:"source layout only, neither compiled nor replayed",
    original:{blob:segmentedBlob, sha256:segmentedDigest},
    certificate:{blob:certificateBlob, sha256:certificateDigest, module:"SunPeelingCertificateA639"},
    reconstructed_sha256:sha256(restored), byte_identical_reconstruction:true,
    exact_compiled_generic_prefix_sha256:verifiedPrefixDigest,
    assembly_payload_sha256:sha256(terminal), assembly_payload_unchanged:true,
    blocks_per_process:size, process_count_excluding_certificate:files.length,
    literal_definitions:85, kernel_chunks:29, terminal_proofs:1,
    public_theorem_count:names.length,
    modules_in_compile_order:files.map(({source,...summary}) => summary)
  }};
}
if (typeof module !== "undefined" && module.exports) module.exports = {splitCandidate};
if (typeof require === "function" && typeof module !== "undefined" && require.main === module) {
  const fs = require("node:fs"), path = require("node:path");
  const [input, upstream, ...args] = process.argv.slice(2);
  verify(input && upstream, "Provide original segmented source and frozen upstream");
  const size = args.length && args[0] !== "--emit" ? Number(args.shift()) : 5;
  verify(!args.length || (args.length === 2 && args[0] === "--emit" && args[1]), "Bad emission arguments");
  const result = splitCandidate(fs.readFileSync(input,"utf8"), fs.readFileSync(upstream,"utf8"), size);
  const manifest = JSON.stringify(result.manifest, null, 2) + "\n";
  if (args.length) {
    const dir = args[1];
    fs.mkdirSync(dir);
    for (const f of result.files) {
      const out = path.join(dir,f.path);
      fs.writeFileSync(out,f.source,{encoding:"utf8",flag:"wx"});
      verify(sha256(fs.readFileSync(out,"utf8")) === f.sha256, "Output mismatch " + f.path);
    }
    fs.writeFileSync(path.join(dir,"arithmetic-plan.json"),manifest,{encoding:"utf8",flag:"wx"});
  }
  process.stdout.write(manifest);
}
