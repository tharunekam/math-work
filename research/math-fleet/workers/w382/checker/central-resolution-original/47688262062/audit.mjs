import {readFileSync} from "node:fs"
import {fileURLToPath} from "node:url"
import {dirname,join} from "node:path"
import {createHash} from "node:crypto"
import {deepStrictEqual} from "node:assert/strict"

const directory=dirname(fileURLToPath(import.meta.url))
const read=path=>readFileSync(join(directory,path),"utf8")
const digest=text=>({bytes:Buffer.byteLength(text,"utf8"),sha256:createHash("sha256").update(text,"utf8").digest("hex")})
const gitHash=text=>createHash("sha1").update("blob "+Buffer.byteLength(text,"utf8")+"\0","utf8").update(text,"utf8").digest("hex")

function auditOriginalCentralResolution(input, digest, gitHash) {
  const fail = message => { throw Error(message); };
  const check = (condition, message) => { if (!condition) fail(message); };
  const source = "6aa7642c2d2ce1e1a5f80a3d85b01673466b2c28";
  const prior = "ea256c557a19175ef7970286c71faa34f7479641";
  const run = 47688262062;
  const compiler = "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)";
  const axioms = ["Classical.choice", "Quot.sound", "propext"];
  const results = [];
  for (const item of input.completed) {
    const {job, log, artifact} = item;
    const lines = log.split("\n").map(line => line.replace(/^\d{4}-\d\d-\d\dT[^ ]+ /, ""));
    const records = [];
    for (const line of lines) {
      if (!line.startsWith("{")) continue;
      try { records.push(JSON.parse(line)); } catch { fail("Malformed JSON record in " + job.id); }
    }
    check(job.status === "completed" && job.conclusion === "success", "Incomplete job " + job.id);
    check(lines.includes(source) && lines.includes(prior), "Checkout identities missing in " + job.id);
    check(lines.includes("lean.tar.zst: OK") && lines.includes(compiler), "Compiler identity missing in " + job.id);
    const receipts = records.filter(record => record.axioms);
    check(receipts.length === 1, "Receipt count mismatch in " + job.id);
    const receipt = receipts[0];
    check(receipt.exit_status === 0 && receipt.compiler === compiler, "Failed receipt in " + job.id);
    const isGeometry = job.name === "geometry";
    let expectedDeclarations;
    let expectedModules = [];
    if (isGeometry) {
      expectedDeclarations = ["Erdos142Interval90.CentralResolution.Edge.missing", "Erdos142Interval90.CentralResolution.bound"];
    } else {
      const coreMatch = /^cases \((\d+)\)$/.exec(job.name);
      check(coreMatch !== null, "Invalid case job name");
      const core = Number(coreMatch[1]);
      const prefix = "CentralRef" + core;
      const namespace = "Erdos142Interval90." + prefix;
      check(receipt.source === source && Number(receipt.run) === run && receipt.core === core, "Receipt source/core/run mismatch");
      check(receipt.full_upper40_kernel_verified === false, "Unexpected aggregate scope");
      check(receipt.target === namespace + ".excluded", "Unexpected target");
      expectedDeclarations = [namespace + ".excluded", namespace + ".GeometricCoverage.covered", "Erdos142Interval90.CentralResolution.bound"];
      for (const field of ["input_rows", "used_input_rows", "used_edges", "derived_rows", "resolutions"]) {
        check(Number.isSafeInteger(receipt[field]) && receipt[field] > 0, "Invalid numeric field " + field);
      }
      for (const field of ["cnf_sha256", "certificate_sha256"]) check(/^[a-f0-9]{64}$/.test(receipt[field]), "Invalid digest");
      check(receipt.used_input_rows <= receipt.input_rows && receipt.used_edges <= receipt.used_input_rows, "Invalid input statistics");
      const sequence = (suffix, count) => Array.from({length: count}, (_, index) => prefix + suffix + String(index).padStart(4, "0"));
      expectedModules = [
        ...sequence("Values", Math.ceil((receipt.used_input_rows + receipt.derived_rows) / 512)),
        prefix + "Wires", prefix + "Table",
        ...sequence("Input", Math.ceil(receipt.used_input_rows / 32)),
        ...sequence("Segment", Math.ceil(receipt.derived_rows / 96)),
        prefix + "Sources000", prefix + "Steps000", prefix + "Coverage", prefix + "Physical"
      ];
    }
    check(JSON.stringify(Object.keys(receipt.axioms).sort()) === JSON.stringify(expectedDeclarations.sort()), "Declaration mismatch");
    for (const declaration of expectedDeclarations) {
      check(JSON.stringify(receipt.axioms[declaration]) === JSON.stringify(axioms), "Axiom mismatch for " + declaration);
    }
    const kernels = records.filter(record => record.kernel);
    check(kernels.every(record => record.exit_status === 0), "Failed kernel record");
    check(new Set(kernels.map(record => record.kernel)).size === kernels.length, "Duplicate kernel record");
    check(JSON.stringify(kernels.map(record => record.kernel).sort()) === JSON.stringify(expectedModules.sort()), "Missing or unexpected kernel module in " + job.id);
    const artifactName = isGeometry ? "central-resolution-geometry" : "central-resolution-" + receipt.core;
    check(artifact.name === artifactName && !artifact.expired, "Artifact mismatch");
    check(artifact.workflow_run.id === run && artifact.workflow_run.head_sha === source, "Artifact workflow mismatch");
    const digestLines = lines.filter(line => /^SHA256 digest of uploaded artifact zip is /.test(line));
    check(digestLines.length === 1, "Artifact digest count mismatch");
    const artifactDigest = digestLines[0].slice("SHA256 digest of uploaded artifact zip is ".length);
    check(artifact.digest === "sha256:" + artifactDigest, "Artifact digest mismatch");
    check(lines.includes(`Artifact ${artifactName} has been successfully uploaded! Final size is ${artifact.size_in_bytes} bytes. Artifact ID is ${artifact.id}`), "Artifact size/id mismatch");
    const fileCountLines = lines.filter(line => /^With the provided path, there will be \d+ files uploaded$/.test(line));
    check(fileCountLines.length === 1, "Artifact file count missing");
    results.push({
      core: isGeometry ? null : receipt.core,
      job_id: job.id,
      name: job.name,
      started_at: job.started_at,
      completed_at: job.completed_at,
      log: {...digest(log), git_blob: gitHash(log), path: `logs/${job.id}.log`},
      expected_generated_modules: expectedModules.length,
      observed_successful_generated_modules: kernels.length,
      module_sequence_complete: true,
      kernel_modules: kernels.map(record => record.kernel).sort(),
      receipt,
      artifact: {
        id: artifact.id, name: artifact.name, size_in_bytes: artifact.size_in_bytes,
        sha256: artifactDigest, expires_at: artifact.expires_at,
        upload_file_count: Number(fileCountLines[0].match(/\d+/)[0]),
        metadata_matches_original_log: true, archive_downloaded_and_rehashed: false
      }
    });
  }
  return {
    audit_schema: 1, audited_at: input.audited_at, original_run_id: run, original_source: source,
    prerequisite_source: prior, compiler, compiler_archive_sha256: "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235",
    audit_method: "Original complete GitHub job logs, immutable checker sources, exact generated-module coverage, and artifact metadata",
    new_kernel_run: false,
    completed_geometry_jobs: results.filter(result => result.core === null).length,
    completed_case_jobs: results.filter(result => result.core !== null).length,
    successful_generated_modules: results.reduce((sum, result) => sum + result.observed_successful_generated_modules, 0),
    distinct_exported_declarations: [...new Set(results.flatMap(result => Object.keys(result.receipt.axioms)))].sort(),
    input_source_files: input.source_files,
    pending_jobs: input.pending_jobs,
    scope: {
      case_theorem: "For s : Nat → Bool, Free s 90 and mask s 45 45 &&& core = core imply count s 0 45 ≤ 19.",
      cases: results.filter(result => result.core !== null).map(result => result.core).sort((a,b) => a-b),
      full_upper40_kernel_verified: false,
      artifact_archive_content_audit: "Pending original ZIP download and member inspection.",
      compiler_acceptance: "The pinned checker rejects nonzero exits, warning/error diagnostics and prohibited proof forms, requires a nonempty compiled object, and audits exactly the requested declarations against propext, Classical.choice and Quot.sound."
    },
    results
  };
}

const input=JSON.parse(read("input.json"))
for(const source of input.source_files){
  const text=read(source.archive_path)
  deepStrictEqual(digest(text),{bytes:source.bytes,sha256:source.sha256})
  deepStrictEqual(gitHash(text),source.git_blob)
}
for(const item of input.completed)item.log=read(item.log_path)
const actual=auditOriginalCentralResolution(input,digest,gitHash)
deepStrictEqual(actual,JSON.parse(read("manifest.json")))
console.log(JSON.stringify({exit_status:0,original_run_id:actual.original_run_id,completed_case_jobs:actual.completed_case_jobs,successful_generated_modules:actual.successful_generated_modules,distinct_exported_declarations:actual.distinct_exported_declarations.length,new_kernel_run:false}))
