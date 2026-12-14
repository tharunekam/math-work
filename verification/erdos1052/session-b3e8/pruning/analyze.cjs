#!/usr/bin/env node
"use strict";
// Static candidate analysis only. No Lean execution and no source edits.
function analyzePrefix(text, extras) {
  const utf8 = s => encodeURIComponent(s).replace(/%[A-Fa-f0-9]{2}|./g,"x").length;
  function mask(s) {
    const a=s.split("");let i=0,depth=0,quoted=false;
    while(i<s.length){
      if(depth){if(s.startsWith("/-",i)){a[i]=a[i+1]=" ";depth++;i+=2;}
        else if(s.startsWith("-/",i)){a[i]=a[i+1]=" ";depth--;i+=2;}
        else{if(s[i]!=="\n")a[i]=" ";i++;}}
      else if(quoted){if(s[i]==="\\"){a[i]=" ";if(i+1<s.length&&s[i+1]!=="\n")a[i+1]=" ";i+=2;}
        else{if(s[i]==='"')quoted=false;if(s[i]!=="\n")a[i]=" ";i++;}}
      else if(s.startsWith("--",i)){let j=s.indexOf("\n",i);if(j<0)j=s.length;while(i<j)a[i++]=" ";}
      else if(s.startsWith("/-",i)){a[i]=a[i+1]=" ";depth=1;i+=2;}
      else if(s[i]==='"'){a[i]=" ";quoted=true;i++;}else i++;
    }
    if(depth||quoted)throw Error("Unterminated comment/string");return a.join("");
  }
  const ident="(?:«[^«»\\n]+»|[\\p{L}_][\\p{L}\\p{N}_'!?]*)", name=ident+"(?:\\."+ident+")*";
  const dec=new RegExp("^(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\\s+)*(theorem|lemma|def|abbrev|opaque|axiom|structure|inductive|instance)\\b(?:\\s+("+name+"))?","u");
  const other=/^(namespace|section|end|open|export|attribute|set_option|variable|universe|import|initialize|syntax|macro|elab|notation|infix|prefix|postfix)\b|^#|^@\[/;
  const tokenPattern=new RegExp("(?<![\\p{L}\\p{N}_'])"+name,"gu");
  const code=mask(text), lines=code.match(/[^\n]*\n|[^\n]+$/g)||[], starts=[];let pos=0;
  for(const line of lines){starts.push(pos);pos+=line.length;}
  const bytes=new Uint32Array(text.length+1);let nbytes=0;
  for(let i=0;i<text.length;){const cp=text.codePointAt(i),wide=cp>0xffff?2:1,nb=cp<128?1:cp<2048?2:cp<65536?3:4;
    if(wide===2)bytes[i+1]=nbytes; i+=wide;nbytes+=nb;bytes[i]=nbytes;}
  if(nbytes!==497795)throw Error("Wrong input byte length");
  const commands=[],issues=[];
  lines.forEach((line,i)=>{const d=line.match(dec),o=line.match(other);if(d||o)commands.push({line:i+1,start:starts[i],kind:d?d[1]:(o[1]||"diagnostic_or_attribute"),name:d?.[2],declaration:!!d,head:line.trimEnd(),id:commands.length});
    else if(/^\s+(?:(?:private|protected|noncomputable)\s+)?(?:def|theorem|lemma|namespace|section)\b/.test(line))issues.push({line:i+1,issue:"Unhandled indented declaration/scope"});});
  const stack=[],scopes=[],decls=[];
  commands.forEach((c,i)=>{const following=commands[i+1]?.start??code.length;const piece=code.slice(c.start,following);const endCode=c.start+piece.trimEnd().length;let e=text.indexOf("\n",endCode);if(e<0)e=text.length;else e++;
    c.end=Math.min(e,following);c.namespace=stack.filter(s=>s.kind==="namespace").map(s=>s.piece).join(".");
    c.scope_stack=stack.map(s=>s.id);
    if(c.declaration&&c.name){c.full=c.name.startsWith("_root_.")?c.name.slice(7):[c.namespace,c.name].filter(Boolean).join(".");
      c.leaf=c.name.split(".").at(-1);c.private=/^(?:noncomputable\s+)?private\b/.test(c.head);
      c.eligible=["theorem","lemma","def","abbrev"].includes(c.kind)&&!/\b(?:unsafe|partial|local|scoped)\b/.test(c.head.split(c.kind)[0]);decls.push(c);}
    else if(["namespace","section"].includes(c.kind)){stack.push({...c,piece:c.kind==="namespace"?c.head.split(/\s+/)[1]:""});}
    else if(c.kind==="end"){const s=stack.pop();if(!s){issues.push({line:c.line,issue:"Unmatched end"});return;}const endName=c.head.split(/\s+/)[1];
      if(endName&&s.kind==="namespace"&&endName!==s.piece)issues.push({line:c.line,issue:"End name mismatch",opened:s.piece,closed:endName});s.close=c;scopes.push(s);}});
  if(stack.length)issues.push({issue:"Unclosed scope",count:stack.length});
  if(issues.length)throw Error(JSON.stringify(issues));
  const byLeaf=new Map(),byId=new Map(decls.map(d=>[d.id,d])),occ=new Map(),dstarts=decls.map(d=>d.start);
  for(const d of decls){if(!byLeaf.has(d.leaf))byLeaf.set(d.leaf,[]);byLeaf.get(d.leaf).push(d);}
  const upper=(a,x)=>{let l=0,r=a.length;while(l<r){let m=(l+r)>>1;if(a[m]<=x)l=m+1;else r=m;}return l;};
  function addOccurrences(s,file){tokenPattern.lastIndex=0;for(const m of s.matchAll(tokenPattern)){let at=m.index;for(const part of m[0].split(".")){
    let owner=null;if(file==="prefix"){const di=upper(dstarts,at)-1;if(di>=0&&at<decls[di].end)owner=decls[di].id;}
    if(byLeaf.has(part)){if(!occ.has(part))occ.set(part,[]);occ.get(part).push({owner,at,line:file==="prefix"?upper(starts,at):s.slice(0,at).split("\n").length,token:m[0],file});}at+=part.length+1;}}}
  addOccurrences(code,"prefix");for(const e of extras)addOccurrences(mask(e.content),e.path);
  const refs=(d,removed=new Set())=>(occ.get(d.leaf)||[]).filter(o=>o.owner!==d.id&&!removed.has(o.owner));
  const removed=new Set(),layers=[];
  for(;;){const layer=decls.filter(d=>d.eligible&&!removed.has(d.id)&&refs(d,removed).length===0);if(!layer.length)break;layers.push(layer);for(const d of layer)removed.add(d.id);}
  function candidate(d,layer){const r=refs(d);return{name:d.full,kind:d.kind,private_source_alias:d.private,source_alias_is_not_kernel_private_name:d.private,namespace:d.namespace,
    start_line_1_based:d.line,end_line_1_based_inclusive:upper(starts,d.end-1),byte_start_0_based:bytes[d.start],byte_end_exclusive:bytes[d.end],bytes:bytes[d.end]-bytes[d.start],
    same_leaf_declaration_count:byLeaf.get(d.leaf).length,self_occurrences_including_declaration:(occ.get(d.leaf)||[]).filter(o=>o.owner===d.id).length,
    external_lexical_references_before_any_deletion:r.length,references_only_from_conditional_candidates:[...new Set(r.filter(o=>removed.has(o.owner)).map(o=>byId.get(o.owner).full))],
    conditional_peel_layer:layer,verified_removable:false,head:d.head.slice(0,200)};}
  const candidates=layers.flatMap((ds,i)=>ds.map(d=>candidate(d,i+1)));
  const originalEmpty=[],conditionalEmpty=[];
  for(const s of scopes){if(s.kind!=="namespace")continue;const body=commands.filter(c=>s.start<c.start&&c.start<s.close.start);
    const isEmpty=body.every(c=>["namespace","section","end"].includes(c.kind));
    const after=body.every(c=>removed.has(c.id)||["namespace","section","end","open"].includes(c.kind));if(!isEmpty&&!after)continue;
    (isEmpty?originalEmpty:conditionalEmpty).push({namespace:[s.namespace,s.piece].filter(Boolean).join("."),open_line:s.line,close_line:s.close.line,
      wrapper_bytes_only:bytes[s.end]-bytes[s.start]+bytes[s.close.end]-bytes[s.close.start],conditional_on_candidate_removal:!isEmpty,verified_removable:false,
      caveat:"An empty namespace may establish a namespace needed by a later open. Namespace availability needs actual elaboration review."});}
  const searches=["exact?","apply?","library_search","aesop","simp?","simp_all?","exact_mod_cast","norm_num","positivity","fun_prop","solve_by_elim"];
  const tacticMentions={};for(const w of searches){const escaped=w.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");tacticMentions[w]=[...code.matchAll(new RegExp("(?<![\\p{L}\\p{N}_'])"+escaped+"(?![\\p{L}\\p{N}_'])","gu"))].length;}
  const first=candidates.filter(x=>x.conditional_peel_layer===1).sort((a,b)=>b.bytes-a.bytes),later=candidates.filter(x=>x.conditional_peel_layer>1).sort((a,b)=>b.bytes-a.bytes);
  const sourceOnlyLaterPins=extras.map(e=>({path:e.path,git_blob:e.git_blob,commit:e.commit,bytes:utf8(e.content)}));
  return{status:"STATIC_CANDIDATES_ONLY_NO_PRUNING_OR_LEAN_RUN",session_id:"sess-20261214-0606-b3e8",
    source:{path:"lemmas/H3Prefix0366.lean",repository:"tharunekam/math-work",commit:"9065dd28374e9b0cb7c9455c510a7a0b0852a76c",git_blob:"8f690ba8a34af414d2b38a0914639c00fdacd6bc",sha256:"7a964dc11f6f285a0a4060c638e2a57cf38cb782f1679dd48db62beef9d12613",bytes:nbytes,lines:lines.length},
    extra_reference_inputs:sourceOnlyLaterPins,
    method:"Mask comments/strings, recognize column-zero commands, track namespace/section scope, and count each identifier component globally. Ambiguous leaf occurrences count against every same-leaf declaration. Iterative layers are conditional on removal of earlier candidates; no elaborated dependency or deletion claim.",
    parser_checks:{scope_balanced:true,unsupported_cases:[],commands:commands.length,named_declarations:decls.length,namespaces:scopes.filter(x=>x.kind==="namespace").length,sections:scopes.filter(x=>x.kind==="section").length},
    environment_caveats:{attribute_commands:commands.filter(c=>c.kind==="attribute"||c.head.startsWith("@[")).map(c=>({line:c.line,head:c.head})),instance_commands_excluded:commands.filter(c=>c.kind==="instance").length,structure_or_inductive_commands_excluded:commands.filter(c=>["structure","inductive"].includes(c.kind)).length,tactic_mentions:tacticMentions,imported_simp_instances_and_tactics_not_analyzed:true,generated_constant_edges_pending:true,private_names_are_only_source_aliases:true},
    budget:{upstream_source_limit_bytes:524288,unmodified_prefix_bytes:nbytes,prefix_only_headroom_bytes:524288-nbytes,current_first_layer_candidate_bytes:first.reduce((s,x)=>s+x.bytes,0),conditional_all_layers_candidate_bytes:candidates.reduce((s,x)=>s+x.bytes,0),all_savings_unverified:true},
    first_layer_candidates:first,conditional_cascade_layers:layers.map((ds,i)=>({layer:i+1,count:ds.length,bytes:ds.reduce((n,d)=>n+bytes[d.end]-bytes[d.start],0),names:ds.map(d=>d.full)})),
    conditional_cascade_candidates:later,original_empty_namespaces:originalEmpty,conditionally_empty_namespaces:conditionalEmpty,
    required_before_any_deletion:["Map source names and private aliases to actual checked constant dependencies.","Retain every declaration reached by final assembly, concrete row proofs, and any public helper roots.","Review generated equations, registered instances/attributes, namespace availability and implicit tactic discovery.","Recompile the exact changed monolithic candidate, replay the kernel, and apply current stock signature/axiom/size checks."],
    no_lean_execution:true,no_source_modification:true,no_branch_or_ref_mutation:true};
}
function packagingAnalysis(){
 const utf8=s=>encodeURIComponent(s).replace(/%[A-Fa-f0-9]{2}|./g,"x").length;
 const rows=[["O",".ordinary","ordinaryRows","ordinaryCells",849],["S",".sixHoles","sixHoleRows","sixHolesCells",73]];
 let aliases="open E1052H3B3e8.IndexedRows WitegRejectedCover WitegNumericInstructions\n";
 for(const[n,m,ws,cs]of rows)aliases+=`private abbrev ${n} := TestAt ${m} ${ws} ${cs}\n`;
 let one=aliases;for(const[n,m,ws,cs,c]of rows)for(let i=0;i<c;i++)one+=`private theorem ${n}${i} : ${n} ${i} := by decide +kernel\n`;
 const plans=[];for(const size of[16,32,64,128,256,849]){let s=aliases,count=0;
 for(const[n,m,ws,cs,c]of rows)for(let first=0;first<c;first+=size){const length=Math.min(size,c-first);count++;
 s+=`private theorem ${n}${first} : Block ${n} ${first} ${length} := by\n  refine ⟨${[...Array(length).fill("?_"),"True.intro"].join(", ")}⟩\n  all_goals decide +kernel\n`;}
 plans.push({maximum_rows_per_block:size,block_declarations:count,template_bytes:utf8(s),savings_vs_named_922_row_template_bytes:utf8(one)-utf8(s),compiled:false});}
 return{status:"UNCOMPILED_PACKAGING_ARITHMETIC_ONLY",named_922_row_template_bytes:utf8(one),templates:plans,includes_final_composition:false,
  contract:"Each hole remains an exact test-equality obligation. True.intro closes only Block's zero-length tail. Compose exact adjacent offsets to cover 849 ordinary and 73 six-hole indices.",
  example:"private theorem O0 : Block O 0 3 := by\n  refine ⟨?_, ?_, ?_, True.intro⟩\n  all_goals decide +kernel",
  caveats:["Templates include the short predicate aliases and block/row declarations, but exclude indexed helper definitions, final block_append composition, options and final canonical theorem.",
  "all_goals decide +kernel repeats every row computation. It neither imports existing proof objects nor cures a false or expensive inherited certificate.",
  "The TestAt predicate uses the numeric certificate checker. Applying decide directly to semantic ClosedAt would rerun the reference search and can be far more expensive.",
  "A block is one theorem, so heartbeat/resource accounting and failure granularity aggregate its rows; smaller blocks support independent verification milestones.",
  "Nested tuple elaboration may need a higher recursion-depth option. No compilation or performance experiment was run.",
  "Mixed worklist/cache proofs should fill the corresponding semantic holes with their actual checked proof terms. Replacing those proofs with decide can reintroduce known timeouts.",
  "Retaining 922 named row declarations and merely referencing them from blocks preserves most declaration-size overhead. Source savings come from packaging verified proof terms within fewer declarations, which itself must be recompiled."]};
}
const fs=require("node:fs"),crypto=require("node:crypto");
const args=process.argv.slice(2);if(args.length<2)throw Error("usage: node analyze.cjs prefix.lean report.json [extra.lean ...]");
const source=fs.readFileSync(args[0],"utf8");
const actual=crypto.createHash("sha256").update(source).digest("hex");if(actual!=="7a964dc11f6f285a0a4060c638e2a57cf38cb782f1679dd48db62beef9d12613")throw Error("Wrong immutable prefix SHA256");
const extras=args.slice(2).map(path=>({path,content:fs.readFileSync(path,"utf8")}));
const report=analyzePrefix(source,extras);report.packaging_analysis=packagingAnalysis();report.reproduce_argv=process.argv;report.analyzer_sha256=crypto.createHash("sha256").update(fs.readFileSync(__filename)).digest("hex");fs.writeFileSync(args[1],JSON.stringify(report,null,2)+"\n");console.log(JSON.stringify({status:report.status,budget:report.budget,candidates:report.first_layer_candidates.length},null,2));
