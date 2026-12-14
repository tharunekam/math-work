function compactSourceReview(row, packet, sources, original, manifest, failures, hash, deepSame) {
const req=(p,s)=>{if(!p)throw Error(s);};
const sq=s=>s.replace(/\s+/g,"");
const read=p=>{req(sources[p]&&typeof sources[p].content==="string","missing source "+p);return sources[p].content;};
const ns="E1052Session9a73.Row"+row, mod="lemmas."+ns,t=packet.target,off=t.checkpoint_offsets;
const recs=[...packet.foundation,packet.checkpoints,...packet.original_segments,...packet.selected_batches,packet.final,packet.literal_audit,packet.named_audit];
req(recs.length===39 && new Set(recs.map(x=>x.repo_path)).size===39,"39 immutable records");
const checked=recs.map(x=>{const z=sources[x.repo_path],h=hash(z.content);req(z.sha===x.git_blob&&h.sha256===x.sha256&&h.bytes===x.bytes,"immutable hash "+x.repo_path);return{path:x.repo_path,module:x.module,...h,git_blob:z.sha};});
const o=manifest.rows[row], failure=failures.find(x=>x.index===row);
req(o.base===t.base&&o.mode===t.mode&&o.original_index===t.original_index&&o.certificate===t.certificate,"exact original manifest position");
req(failure&&deepSame(failure.original_record.row,o)&&failure.original_compile_command.exit_code!==0,"preserved original failure");
req(hash(original.content).sha256===packet.original_header.sha256&&original.sha===packet.original_header.git_blob,"immutable original header");
req((original.content.match(/0x[0-9a-f]+/g)||[]).length===2&&(original.content.match(/0x[0-9a-f]+/g)||[]).every(x=>x===t.certificate),"original full literal twice");
req(off.length===28&&off.every((x,i)=>x===(i<27?i*32:t.terminal_actions)),"all28 exact offsets");
const cp=read(packet.checkpoints.repo_path);
req(cp.includes("def cell : Nat := "+t.certificate+"\n"),"complete cell binding");
for(const s of ["def cut : Nat := 2 ^ (cell % 128)","def initialCode : Nat := WitegNumericInstructions.expand (cell >>> 7)","def codeAt (n : Nat) : Nat := initialCode / 9 ^ n","(55, some ⟨2048, [31, 223, 607], WitegForest.Fraction.one⟩)"])req(cp.includes(s),"exact constant "+s);
req(cp.includes("WitegSingleExceptions.filter")&&cp.includes("(WitegForest.makeConfig "+t.base+" 53 ."+t.mode+") root path code"),"original filter/config");
const paths=[...cp.matchAll(/^def path(\d{3}) : Option E1052Session9a73.Path := (.*)$/gm)];
req(paths.length===28&&paths.every((x,i)=>Number(x[1])===i),"all28 paths");
req(paths[0][2]==="some []"&&paths[27][2]==="none","exact endpoint paths");
req(paths.slice(0,27).every(x=>/^some \[(?:\(\d+,\d+\)(?:,\(\d+,\d+\))*)?\]$/.test(x[2])),"complete candidate path syntax");
let word=BigInt(t.certificate)>>7n, digits=[];
while(word){if(word&1n){digits.push(8);word>>=1n;}else{digits.push(Number((word>>1n)&1n));word>>=2n;}}
req(digits.length===t.encoded_actions&&Number(BigInt(t.certificate)%128n)===t.cut_exponent,"original cut and packed encoding count");
req(t.terminal_actions===t.encoded_actions+t.trailing_zero_actions,"all terminal zero actions");
const body=s=>{const begin="import "+mod+".Checkpoints\n\nnamespace "+ns+"\n\n",end="\nend "+ns+"\n";req(s.startsWith(begin)&&s.endsWith(end),"batch/segment framing");return s.slice(begin.length,-end.length).trim()+"\n";};
const originalBodies=[];
for(let i=0;i<27;i++){
 const x=packet.original_segments[i],id=String(i).padStart(3,"0"),next=String(i+1).padStart(3,"0"),fuel=off[i+1]-off[i];
 req(x.index===i&&x.start_action===off[i]&&x.end_action===off[i+1]&&x.fuel===fuel,"exact edge offset");
 const b=body(read(x.repo_path));req(hash(b).sha256===x.body_sha256,"original body hash");
 const expected="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 30000000 in\n"+
 "theorem checked"+id+" :\ncheckCachedFrontierSegment WitegSingleExceptions.filter "+t.base+" 53 ."+t.mode+" cut "+fuel+" root\npath"+id+" (codeAt "+off[i]+") path"+next+" (codeAt "+off[i+1]+") = true := by decide +kernel\n"+
 "theorem transition"+id+" :\nR path"+id+" (codeAt "+off[i]+") = R path"+next+" (codeAt "+off[i+1]+") :=\ncheckCachedFrontierSegment_preserves_residual WitegSingleExceptions.filter "+t.base+" 53 ."+t.mode+" cut "+fuel+" root\npath"+id+" (codeAt "+off[i]+") path"+next+" (codeAt "+off[i+1]+") checked"+id+"\n";
 req(sq(b)===sq(expected),"unweakened segment statement "+i);originalBodies.push(b);
}
const groups=[Array.from({length:8},(_,i)=>i),Array.from({length:8},(_,i)=>i+8),Array.from({length:8},(_,i)=>i+16),[24,25,26]];
req(deepSame(packet.selected_batches.map(x=>x.segments),groups),"four disjoint exact batches");
for(const b of packet.selected_batches)req(body(read(b.repo_path))===b.segments.map(i=>originalBodies[i]).join("\n"),"unchanged batched theorem bodies");
const final=read(packet.final.repo_path),literal=read(packet.literal_audit.repo_path);
const type=(s,n)=>{const a=[...s.matchAll(new RegExp("\\btheorem\\s+"+n+"\\s*:\\s*(.*?)\\s*:=","gs"))];req(a.length===1,"one exact closed type "+n);return sq(a[0][1]);};
for(const [old,n]of[["position","exact_original_position"],["accepted","exact_original_test"],["closed","exact_original_closure"]])req(type(original.content,old)===type(literal,n),"unweakened full literal "+n);
req(type(final,"accepted")===sq("test ."+t.mode+" "+t.base+" cell = true")&&type(final,"closed")===sq("(searchMode "+t.base+" 53 ."+t.mode+").unresolved = 0"),"closed final theorem signatures");
req(deepSame([...final.matchAll(/:= transition(\d{3})/g)].map(x=>Number(x[1])),Array.from({length:27},(_,i)=>i)),"all27 compose in order");
req(final.includes("cell configuration_valid base_positive\n    cutoff_gt_four denominator_positive result"),"four original guards preserved");
req(packet.final_symbolic_template_nonimport_sha256==="efee46424bf424a633ec9205359042ef83a4bfc628d8b774e40f9ca729f5a847","original shared template provenance");
req(hash(final).sha256===packet.final.sha256,"unchanged full immutable Final source");
const finalNonimportSha=hash(final.slice(final.indexOf("\n/-!"))).sha256;
const finalNames=["position","configuration_valid","base_positive","cutoff_gt_four","denominator_positive","initial_code","terminal_code","complete_frontier","residual_closed","accepted","closed"].map(x=>ns+"."+x).concat(["exact_original_position","exact_original_test","exact_original_closure"].map(x=>ns+"Audit."+x));
const allNames=Array.from({length:27},(_,i)=>["checked","transition"].map(x=>ns+"."+x+String(i).padStart(3,"0"))).flat().concat(finalNames);
const printed=s=>[...s.matchAll(/^#print axioms ([A-Za-z0-9_.']+)$/gm)].map(x=>x[1]);
req(deepSame(printed(literal),finalNames)&&deepSame(printed(read(packet.named_audit.repo_path)),allNames),"14+68 fixed exact audit names");
const selected=[...packet.foundation,packet.checkpoints,...packet.selected_batches,packet.final,packet.literal_audit,packet.named_audit];
req(selected.length===12&&selected.reduce((a,x)=>a+x.bytes,0)===packet.selected_source_bytes,"12 selected module bytes");
const order=selected.map(x=>x.module),earlier=new Set();
for(const x of selected){const imports=[...read(x.repo_path).matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(z=>z[1]);req(deepSame(imports,x.imports)&&imports.every(z=>earlier.has(z)||z==="Init"||z.startsWith("Init.")),"closed exact imports "+x.module);earlier.add(x.module);}
return{status:"PASS_SOURCE_REVIEW_ONLY",row,final_nonimport_sha256:finalNonimportSha,original_shared_template_nonimport_sha256:packet.final_symbolic_template_nonimport_sha256,source_session:packet.session_id,target:t,original_manifest_row:o,original_failure:failure,source_bindings:checked,selected_module_order:order,selected_source_bytes:packet.selected_source_bytes,complete_segments:27,complete_compact_paths:28,all_four_original_guards:true,unweakened_original_literal_contracts:3,unique_audit_targets:68,printed_audit_reports:82,assumptions:"No numerical proof acceptance is inferred from this source-only review; all12 actual compile and separate target replay gates remain required."};
}
