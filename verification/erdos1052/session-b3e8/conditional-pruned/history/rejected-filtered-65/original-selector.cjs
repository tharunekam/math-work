// Source-only reachability assessment. No deletion or Lean acceptance is implied.
const fs = require('node:fs');
const crypto = require('node:crypto');
const root = '/workspace/scratch/e506368d25fb';
const read = p => fs.readFileSync(root + '/' + p, 'utf8');
const sha = s => crypto.createHash('sha256').update(s).digest('hex');
const original = read('h3-inputs/H3Prefix0366.lean');
if (sha(original) !== '7a964dc11f6f285a0a4060c638e2a57cf38cb782f1679dd48db62beef9d12613') throw Error('prefix binding');
let parser = read('math-work/verification/erdos1052/session-b3e8/pruning/analyze.cjs');
const parserGitSha = crypto.createHash('sha1').update('blob ' + Buffer.byteLength(parser) + '\0').update(parser).digest('hex');
if (parserGitSha !== 'f81274361706e467f6a2d3397344a3467d8a473a') throw Error('parser Git binding');
const parserSha = sha(parser);
const cut = parser.indexOf('const fs=require(');
if (cut < 0 || !parser.includes('  const byLeaf=new Map()')) throw Error('parser layout');
parser = parser.slice(0, cut).replace(/^#![^\n]*\n/, '').replace('  const byLeaf=new Map()', '  return {decls,commands,scopes,issues,masked_code:code};\n  const byLeaf=new Map()');
const parsed = new Function(parser + '\nreturn analyzePrefix(arguments[0], []);')(original);
const graphText = read('h3-work/glue-result-49236918837/dependencies/constant-dependencies.json');
const graph = JSON.parse(graphText);
if (graph.missing_constants.length) throw Error('missing graph constants');
const normalize = n => n.replace(/^_private\..*?\.\d+\./, '');
const settings = {
  all_eight_verified_roots: graph.roots,
  registered_and_numeric_single: graph.roots.filter(r => ['WitegRejectedCover.registered_of_rows', 'WitegNumericInstructions.single'].includes(r.root)),
  conditional_registered_only: graph.roots.filter(r => r.root === 'WitegRejectedCover.registered_of_rows'),
};
const report = {
  session_id: 'sess-20261214-0606-b3e8',
  status: 'ACTUAL_ENVIRONMENT_GRAPH_SOURCE_ANALYSIS_ONLY',
  source_pruning_performed: false,
  actual_graph_sha256: sha(graphText),
  original_prefix_sha256: sha(original),
  parser_sha256: parserSha,
  root_module_names_normalized_only_for_source_mapping: true,
  declarations: parsed.decls.length,
  analyses: {},
};
for (const [label, roots] of Object.entries(settings)) {
  const names = [...new Set(roots.flatMap(r => r.relevant_constants).map(normalize))];
  const unused = parsed.decls.filter(d => d.eligible && !names.some(n => n === d.full || n.startsWith(d.full + '.')));
  report.analyses[label] = {
    retained_roots: roots.map(r => r.root),
    named_constants: names.length,
    candidates: unused.map(d => ({name:d.full,kind:d.kind,private:d.private,start:d.start,end:d.end,bytes:Buffer.byteLength(original.slice(d.start,d.end)),line:d.line})).sort((a,b)=>b.bytes-a.bytes),
    candidate_bytes: unused.reduce((n,d)=>n+Buffer.byteLength(original.slice(d.start,d.end)),0),
    caveat: 'Reachability excludes elaboration-time simp/instance effects and future segmented helper imports. Any candidate source must compile/replay and retain exact original contracts; raw graph absence is not permission to delete silently.',
  };
}
fs.writeFileSync(root + '/h3-work/graph-pruning-b3e8/report.json', JSON.stringify(report,null,2)+'\n');
console.log(JSON.stringify({status:report.status,actual_graph_sha256:report.actual_graph_sha256,analyses:Object.fromEntries(Object.entries(report.analyses).map(([k,v])=>[k,{count:v.candidates.length,bytes:v.candidate_bytes}]))}));

// A separate pending candidate. It is not substituted for the checked prefix.
const factored = read('h3-work/conditional-independent-review-b3e8/H3ConditionalSuffixB3e8.lean');
if (sha(factored) !== '3a40781b5f0cdc4f60033205eac76d8c7d4a74563ce6867173dc40263bc7b8fe') throw Error('factored source binding');
let candidate = factored;
const removals = [];
for (const item of report.analyses.all_eight_verified_roots.candidates) {
  const d = parsed.decls.find(d => d.full === item.name && d.start === item.start);
  let start = d.start, commandIndex = d.id;
  while (commandIndex > 0) {
    const previous = parsed.commands[commandIndex-1];
    if (previous.kind !== 'set_option' || !/\bin\s*$/.test(previous.head) || parsed.masked_code.slice(previous.end,start).trim()) break;
    start = previous.start; commandIndex--;
  }
  const previousEnd = commandIndex ? parsed.commands[commandIndex-1].end : 0;
  const gap = original.slice(previousEnd,start);
  const doc = gap.lastIndexOf('/--');
  if (doc >= 0) {
    const ending = gap.indexOf('-/',doc+3);
    if (ending >= 0 && !gap.slice(ending+2).trim()) start = previousEnd+doc;
  }
  const exact = original.slice(start,d.end);
  if (!exact || candidate.indexOf(exact) < 0 || candidate.indexOf(exact) !== candidate.lastIndexOf(exact)) throw Error('nonunique exact removal: '+d.full);
  const position = candidate.indexOf(exact);
  candidate = candidate.slice(0,position) + candidate.slice(position+exact.length);
  removals.push({name:d.full,candidate_position_at_removal:position,original_character_start:start,original_character_end:d.end,bytes:Buffer.byteLength(exact),sha256:sha(exact),removed_text:exact});
}
// Exact reverse reconstruction is independently checkable from this delta.
let reconstructed = candidate;
for (const r of [...removals].reverse()) {
  const p = r.candidate_position_at_removal;
  reconstructed = reconstructed.slice(0,p) + r.removed_text + reconstructed.slice(p);
}
if (reconstructed !== factored) throw Error('exact inverse mismatch');
const registered = /theorem registered_of_rows[\s\S]*?end WitegRejectedCover/;
if (factored.match(registered)?.[0] !== candidate.match(registered)?.[0]) throw Error('registered theorem changed');
const manifest = {session_id:report.session_id,status:'UNCOMPILED_PRUNING_CANDIDATE_ONLY',actual_graph_sha256:report.actual_graph_sha256,input_sha256:sha(factored),output_sha256:sha(candidate),input_bytes:Buffer.byteLength(factored),output_bytes:Buffer.byteLength(candidate),removed_declarations:removals.length,bytes_removed:Buffer.byteLength(factored)-Buffer.byteLength(candidate),exact_inverse_reconstruction:true,original_table_bodies_untouched:true,registered_theorem_unchanged:true,lemma_signatures_not_weakened:true,lean_gate:'PENDING',stock_verdict:null,removals};
fs.writeFileSync(root+'/h3-work/graph-pruning-b3e8/H3PrunedConditionalB3e8.lean',candidate);
fs.writeFileSync(root+'/h3-work/graph-pruning-b3e8/candidate-manifest.json',JSON.stringify(manifest,null,2)+'\n');
console.log(JSON.stringify({candidate_bytes:manifest.output_bytes,removed_bytes:manifest.bytes_removed,removed_declarations:manifest.removed_declarations,sha256:manifest.output_sha256,lean_gate:'PENDING'}));
