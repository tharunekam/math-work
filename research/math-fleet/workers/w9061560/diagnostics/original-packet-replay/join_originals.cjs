"use strict";
function joinSources(reduction, cases, git, sha256) {
  const ensure=(pass,reason)=>{if(!pass)throw Error(reason)};
  const compact=s=>s.trim().replace(/\s+/g," ");
  const fields=(s)=>[...s.matchAll(/c (\d+) = (true|false)/g)].map(m=>[Number(m[1]),m[2]==="true"]);
  const masks=xs=>xs.reduce(([red,blue],[p,val])=>val?[red|1n<<BigInt(p),blue]:[red,blue|1n<<BigInt(p)],[0n,0n]);
  const choices=[], totals={source_packet_roots:0,packed_checks:0,starting_states:0,binary_splits:0,forced_rounds:0,terminal_conflicts:0};
  const details=[];
  const target="Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4";
  ensure(git(reduction)==="f38f52e2d00fa28e8c22e147411c0f9253682de4","Parent reduction bytes");
  ensure(cases.length===4,"Expected four positive proof attempts");
  for(let k=1;k<=4;k++){
    const {source,receipt}=cases[k-1];
    ensure(receipt.input.filename==="proofs/"+target+".R1.H"+k+".lean","Candidate target");
    ensure(git(source)===receipt.input.git_blob && sha256(source)===receipt.input.sha256,"Candidate byte hashes");
    ensure(source.startsWith("import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1\n"),"Changed prerequisite");
    const block=reduction.split("def H"+k+" : Prop :=\n")[1].split(/\n\n/)[0];
    const lines=block.split("\n"),anchorLine=lines.find(x=>x.includes("c 108 = true")),anchor=fields(anchorLine);
    ensure(JSON.stringify(anchor)===JSON.stringify([[108,true],[110,true],[97,false],[103,false],[109,false],[217,false]]),"Anchor order or value changed");
    const first=block.indexOf("    (("),last=block.indexOf(" →\n    ∃",first);
    ensure(first>=0&&last>first,"Malformed condition");
    const all=block.slice(first,last).split("∨").map(s=>{
      const plain=compact(s.replace(/[()]/g,""));
      const qs=fields(plain);
      ensure(qs.map(([p,b])=>"c "+p+" = "+b).join(" ∧ ")===plain,"Unknown logical connective");
      ensure(qs.every(([p])=>56<=p && p<=82 && !(p%2)) && new Set(qs.map(x=>x[0])).size===qs.length,"Repeated or unknown case coordinate");
      return qs;
    });
    const goal=compact(block.slice(last+" →\n".length));
    const recognized=/def Goal \(N : Nat\) \(c : Nat → Bool\) : Prop :=\n([\s\S]*?)\ndef Bit /.exec(source);
    ensure(recognized && compact(recognized[1]).replace(/\bN\b/g,"218")===goal,"Different positive progression formula");
    const red=[...source.matchAll(/^def red(\d+) : Nat := (0x[0-9a-f]+)$/gm)],blue=[...source.matchAll(/^def blue(\d+) : Nat := (0x[0-9a-f]+)$/gm)];
    ensure(all.length===red.length&&red.length===blue.length,"Seed cardinalities");
    all.forEach((qs,j)=>{
      const [r,b]=masks(anchor.concat(qs));ensure((r&b)===0n && Number(red[j][1])===j && Number(blue[j][1])===j && BigInt(red[j][2])===r && BigInt(blue[j][2])===b,"Wrong source seed: H"+k+"/"+j);
      choices.push({case:k,seed:j,fixed:qs});
    });
    let next=0,states=0,rounds=0,split=0,closed=0;
    for(const row of receipt.ledger){
      ensure(row.from===next&&row.to>next,"A replay range is missing");
      next=row.to;states+=row.states;rounds+=row.rounds;split+=row.splits.reduce((a,b)=>a+b,0);closed+=row.clashes.reduce((a,b)=>a+b,0);
    }
    ensure(next===receipt.packets&&states===receipt.states&&rounds===receipt.rounds&&split===receipt.total_branch_nodes&&closed===receipt.computed_closed_states&&closed===states+split,"Incomplete case search forest");
    const counts={source_packet_roots:receipt.input_chunk_roots??receipt.roots,packed_checks:next,starting_states:states,binary_splits:split,forced_rounds:rounds,terminal_conflicts:closed};
    for(const f of Object.keys(counts))totals[f]+=counts[f];
    details.push({case:k,seeds:all.length,source_blob:git(source),...counts});
  }
  const distributions=[0,0,0,0],seedSelections=choices.map(()=>0);
  for(let word=0;word<(1<<14);word++){
    const compatible=choices.map((c,i)=>c.fixed.every(([p,b])=>Boolean(word&(1<<((p-56)/2)))===b)?i:-1).filter(i=>i>=0);
    ensure(compatible.length===1,"Partition is ambiguous or missing an assignment: "+word);
    const j=compatible[0];distributions[choices[j].case-1]++;seedSelections[j]++;
  }
  ensure(JSON.stringify(distributions)===JSON.stringify([10240,5120,664,360]),"Wrong registered partition");
  return {scope:"The original four candidate source tables, their exact case/goal binding, and a complete independent arithmetic evaluation. Upstream stock acceptance remains a separate requirement.",registered_target:target,reduction_blob:git(reduction),source_board_cells:218,registered_colors_checked:6,case_boolean_variables:14,all_assignments_covered:1<<14,assignments_per_case:distributions,assignments_per_seed:seedSelections,source_cases:details,totals};
}
if(typeof module!=="undefined" && require.main===module){
  const fs=require("node:fs"),crypto=require("node:crypto"),args=process.argv.slice(2);
  if(args.length!==9)throw Error("Pass the reduction followed by each H1 through H4 source and replay JSON pair");
  const read=p=>fs.readFileSync(p,"utf8"),pairs=[];
  for(let i=1;i<args.length;i+=2)pairs.push({source:read(args[i]),receipt:JSON.parse(read(args[i+1]))});
  const hash=(text)=>crypto.createHash("sha256").update(text).digest("hex");
  const git=(text)=>crypto.createHash("sha1").update("blob "+Buffer.byteLength(text)+"\0").update(text).digest("hex");
  console.log(JSON.stringify(joinSources(read(args[0]),pairs,git,hash),null,2));
}
if(typeof module!=="undefined")module.exports=joinSources;
