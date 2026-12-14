#!/usr/bin/env node
"use strict";
/*
Source-only pruning selector for the exact E1052 conditional prefix.
No Lean acceptance or complete H3 result is inferred from source reachability.
*/
const fs = require("node:fs");
const crypto = require("node:crypto");

function need(ok, message) { if (!ok) throw Error(message); }
const sha = value => crypto.createHash("sha256").update(value).digest("hex");
const blob = value => crypto.createHash("sha1")
  .update("blob " + Buffer.byteLength(value) + "\0").update(value).digest("hex");
const names = ["prefix", "base", "graph", "parser", "output", "manifest", "report"];
const args = {};
for (let i = 2; i < process.argv.length; i += 2) {
  const key = process.argv[i];
  need(key.startsWith("--") && names.includes(key.slice(2)) &&
    process.argv[i + 1] && !(key.slice(2) in args), "exact named arguments");
  args[key.slice(2)] = process.argv[i + 1];
}
need(Object.keys(args).length === names.length, "all named paths are required");
const inputs = Object.fromEntries(["prefix", "base", "graph", "parser"]
  .map(key => [key, fs.readFileSync(args[key])]));
const bindings = {
  prefix: {bytes:497795, sha256:"7a964dc11f6f285a0a4060c638e2a57cf38cb782f1679dd48db62beef9d12613",
    git_blob:"8f690ba8a34af414d2b38a0914639c00fdacd6bc"},
  base: {bytes:485623, sha256:"3a40781b5f0cdc4f60033205eac76d8c7d4a74563ce6867173dc40263bc7b8fe",
    git_blob:"b352d97aa02d75ed5c4022551438035499c3a7bb"},
  graph: {bytes:2924805, sha256:"695024e922556aeff7de180ff99c282f50f92a29c99d191289362e0eb3911415",
    git_blob:"11c5371fa26d4bd3115d5ed6507f762aeca417d8"},
  parser: {git_blob:"f81274361706e467f6a2d3397344a3467d8a473a"}
};
for (const key of Object.keys(inputs)) {
  const value = inputs[key], b = bindings[key];
  need(blob(value) === b.git_blob, "input Git blob: " + key);
  if (b.bytes) need(value.length === b.bytes && sha(value) === b.sha256, "input bytes: " + key);
  need(Buffer.from(value.toString("utf8"), "utf8").equals(value), "strict UTF-8 input: " + key);
  bindings[key] = {git_blob:blob(value), bytes:value.length, sha256:sha(value)};
}
const original = inputs.prefix.toString("utf8");
const base = inputs.base.toString("utf8");
const graph = JSON.parse(inputs.graph.toString("utf8"));
const expectedRoots = [
  "WitegRejectedCover.registered_of_rows", "WitegNumericInstructions.single",
  "WitegNumericInstructions.verify", "WitegNumericInstructions.finish",
  "WitegRejectedCover.assemble", "WitegRejectedCover.RowsClosed",
  "E1052H3B3e8.IndexedRows.rowsClosed_of_semantic_blocks",
  "E1052H3B3e8.GlueTypeGuard.registered_of_semantic_blocks"
];
need(JSON.stringify(graph.roots.map(r => r.root)) === JSON.stringify(expectedRoots), "exact eight graph roots");
need(graph.missing_constants.length === 0 &&
  graph.roots.every(r => r.missing_constants.length === 0), "complete checked-environment graph");
need(graph.roots.every(r => Array.isArray(r.reachable_constants) && r.reachable_constants.length > 0),
  "full reachable-constant lists required; filtered relevant_constants are not a deletion basis");
let parser = inputs.parser.toString("utf8");
const cut = parser.indexOf("const fs=require(");
const marker = "  const byLeaf=new Map()";
need(cut > 0 && parser.slice(0, cut).split(marker).length === 2, "pinned parser extraction shape");
parser = parser.slice(0, cut).replace(/^#![^\n]*\n/, "").replace(marker,
  "  return {decls,commands,scopes,issues,masked_code:code};\n" + marker);
const parsed = new Function(parser + "\nreturn analyzePrefix(arguments[0], []);")(original);
need(parsed.issues.length === 0 && parsed.decls.length === 833, "original parser invariants");
const normalizePrivate = name => name.replace(
  /^_private\.(?:PureNumericDefault|H3SemanticTailB3e8|IndexedRowsB3e8)\.\d+\./, "");
const rawReachable = [...new Set(graph.roots.flatMap(r => r.reachable_constants))];
const reachable = [...new Set(rawReachable.map(normalizePrivate))];
const filtered = [...new Set(graph.roots.flatMap(r => r.relevant_constants).map(normalizePrivate))];
const used = (d, set) => set.some(n => n === d.full || n.startsWith(d.full + "."));
const eligible = parsed.decls.filter(d => d.eligible);
const initial = eligible.filter(d => !used(d, reachable));
const oldFiltered = eligible.filter(d => !used(d, filtered));
const candidates = new Set(initial.map(d => d.id));
const byId = new Map(parsed.decls.map(d => [d.id, d]));
const byLeaf = new Map();
for (const d of parsed.decls) {
  if (!byLeaf.has(d.leaf)) byLeaf.set(d.leaf, []);
  byLeaf.get(d.leaf).push(d);
}
const identifier = "(?:«[^«»\\n]+»|[\\p{L}_][\\p{L}\\p{N}_'!?]*)";
const tokens = new RegExp("(?<![\\p{L}\\p{N}_'])" + identifier + "(?:\\." + identifier + ")*", "gu");
const starts = parsed.decls.map(d => d.start);
const occurrences = new Map();
function upper(a, x) {
  let low = 0, high = a.length;
  while (low < high) { const mid = (low + high) >> 1; if (a[mid] <= x) low = mid + 1; else high = mid; }
  return low;
}
for (const match of parsed.masked_code.matchAll(tokens)) {
  const index = upper(starts, match.index) - 1;
  const owner = index >= 0 && match.index < parsed.decls[index].end ? parsed.decls[index].id : null;
  for (const part of match[0].split(".")) if (byLeaf.has(part)) {
    if (!occurrences.has(part)) occurrences.set(part, []);
    occurrences.get(part).push({owner, at:match.index, token:match[0]});
  }
}
const restored = [];
const contractNames = ["WitegRejectedCover.row_counts"];
for (const full of contractNames) {
  const matches = parsed.decls.filter(d => d.full === full);
  need(matches.length === 1, "unambiguous exact contract source name: " + full);
  if (candidates.delete(matches[0].id))
    restored.push({name:full, reason:"required exact original row-count contract", references:[]});
}
let rounds = 0;
for (;;) {
  const restore = [];
  for (const id of candidates) {
    const d = byId.get(id);
    const refs = (occurrences.get(d.leaf) || []).filter(o => o.owner !== id && !candidates.has(o.owner));
    if (refs.length) restore.push({d, refs});
  }
  if (!restore.length) break;
  rounds++;
  for (const {d, refs} of restore) {
    candidates.delete(d.id);
    restored.push({name:d.full, round:rounds, reason:"conservative surviving-source reference",
      reference_count:refs.length,
      references:refs.slice(0, 20).map(r => ({from:r.owner === null ? null : byId.get(r.owner).full, token:r.token}))});
  }
}
const selected = initial.filter(d => candidates.has(d.id));
need(selected.length === 40, "exact reviewed 40-declaration selection");
need(selected.every(d => !(occurrences.get(d.leaf) || []).some(
  o => o.owner !== d.id && !candidates.has(o.owner))), "no surviving lexical reference to removed leaf");
let candidate = base;
const removals = [];
for (const d of selected) {
  let start = d.start, commandIndex = d.id;
  while (commandIndex > 0) {
    const previous = parsed.commands[commandIndex - 1];
    if (previous.kind !== "set_option" || !/\bin\s*$/.test(previous.head) ||
      parsed.masked_code.slice(previous.end, start).trim()) break;
    start = previous.start;
    commandIndex--;
  }
  const previousEnd = commandIndex ? parsed.commands[commandIndex - 1].end : 0;
  const gap = original.slice(previousEnd, start), doc = gap.lastIndexOf("/--");
  if (doc >= 0) {
    const ending = gap.indexOf("-/", doc + 3);
    if (ending >= 0 && !gap.slice(ending + 2).trim()) start = previousEnd + doc;
  }
  need(commandIndex === 0 || !parsed.commands[commandIndex - 1].head.startsWith("@["),
    "separate declaration attribute requires explicit review: " + d.full);
  const exact = original.slice(start, d.end);
  const position = candidate.indexOf(exact);
  need(exact && position >= 0 && position === candidate.lastIndexOf(exact), "unique exact source removal: " + d.full);
  removals.push({name:d.full, private_source_alias:d.private,
    candidate_byte_position_at_removal:Buffer.byteLength(candidate.slice(0, position)),
    original_byte_start:Buffer.byteLength(original.slice(0, start)),
    original_byte_end:Buffer.byteLength(original.slice(0, d.end)),
    bytes:Buffer.byteLength(exact), sha256:sha(exact), removed_text:exact});
  candidate = candidate.slice(0, position) + candidate.slice(position + exact.length);
}
const output = Buffer.from(candidate);
let inverse = output;
for (const item of [...removals].reverse()) {
  const p = item.candidate_byte_position_at_removal;
  inverse = Buffer.concat([inverse.subarray(0, p), Buffer.from(item.removed_text), inverse.subarray(p)]);
}
need(inverse.equals(inputs.base), "exact byte inverse of every removal");
need(output.length === 465215 && inputs.base.length - output.length === 20408, "reviewed byte accounting");
const tables = text => [...text.matchAll(/^def (ordinary\d+|sixHoles\d+) : List Nat := \[([^\]]*)\]/gm)]
  .map(m => ({name:m[1], body_sha256:sha(m[2]), bytes:Buffer.byteLength(m[2])}));
need(tables(base).length === 24 && JSON.stringify(tables(base)) === JSON.stringify(tables(candidate)),
  "all 24 original factored table bodies untouched");
const registered = /theorem registered_of_rows[\s\S]*?end WitegRejectedCover/;
need(base.match(registered)?.[0] === candidate.match(registered)?.[0], "registered theorem unchanged");
const rowCounts = /theorem row_counts[^\n]*\n/;
need(base.match(rowCounts)?.[0] === candidate.match(rowCounts)?.[0], "original row-count declaration unchanged");
const privateNames = rawReachable.filter(n =>
  /^_private\.(?:PureNumericDefault|H3SemanticTailB3e8|IndexedRowsB3e8)\.\d+\./.test(n));
const report = {
  schema:"e1052-corrected-pruning-source-review-v1", session_id:"sess-20261214-0606-b3e8",
  status:"SOURCE_REVIEW_ONLY_LEAN_PENDING", inputs:bindings, roots:expectedRoots,
  graph_provenance:"Accepted PureNumericDefault plus semantic-tail/bridge environment; original single-file prefix differs in seven numeric proof bodies. This graph is guidance, not a source-elaboration verdict.",
  raw_reachable_names:rawReachable.length, normalized_reachable_names:reachable.length,
  source_declarations:parsed.decls.length, checked_private_names:privateNames.length,
  private_name_mapping:"Normalize only the three exact source module prefixes; preserve source namespaces and generated descendant names. Name or descendant reachability keeps the full source declaration.",
  original_filtered_candidate_count:oldFiltered.length,
  restored_by_full_reachability:oldFiltered.filter(d => used(d, reachable)).map(d => d.full),
  full_reachability_candidate_count:initial.length, required_contract_names:contractNames,
  restored_for_surviving_source:restored, surviving_source_fixpoint_rounds:rounds,
  conservative_name_resolution:"Every matching identifier component counts against all same-leaf declarations. Ambiguous names therefore retain declarations.",
  removal_count:removals.length, bytes_removed:inputs.base.length - output.length,
  removed_names:removals.map(r => r.name), no_remaining_source_references:true,
  parser_instances_structures_attributes_and_namespace_wrappers_not_removed:true,
  exact_inverse_reconstruction:true, original_24_table_bodies_unchanged:true,
  original_registered_theorem_unchanged:true, original_row_counts_unchanged:true,
  no_Lean_execution:true, full_H3_proof:false, stock_verdict:null
};
const manifest = {
  schema:"e1052-corrected-pruning-delta-v1", session_id:report.session_id,
  status:"UNCOMPILED_PRUNING_CANDIDATE_ONLY", actual_graph_sha256:bindings.graph.sha256,
  input_sha256:bindings.base.sha256, input_git_blob:bindings.base.git_blob,
  output_sha256:sha(output), output_git_blob:blob(output),
  input_bytes:inputs.base.length, output_bytes:output.length,
  removed_declarations:removals.length, bytes_removed:inputs.base.length - output.length,
  exact_inverse_reconstruction:true, original_table_bodies_untouched:true,
  registered_theorem_unchanged:true, original_row_counts_unchanged:true,
  lemma_signatures_not_weakened:true, lean_gate:"PENDING", full_H3_proof:false, stock_verdict:null,
  selection_report_sha256:sha(JSON.stringify(report, null, 2) + "\n"), removals
};
fs.writeFileSync(args.output, output);
fs.writeFileSync(args.manifest, JSON.stringify(manifest, null, 2) + "\n");
fs.writeFileSync(args.report, JSON.stringify(report, null, 2) + "\n");
console.log(JSON.stringify({status:report.status, removal_count:removals.length,
  bytes_removed:manifest.bytes_removed, candidate_bytes:output.length,
  candidate_sha256:sha(output), candidate_git_blob:blob(output),
  exact_inverse:true, private_name_mapping_reviewed:true, full_H3_proof:false}));
