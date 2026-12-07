import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {createHash} from "node:crypto";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {repairMask} from "../../unseeded-pair/memo/positive-subgraphs/shared-mask-repair/repair.mjs";
import {verifiedBoards} from "../forbidden/independent.mjs";

const here=path.dirname(fileURLToPath(import.meta.url));
const worker=path.resolve(here,"../..");
const read=name=>readFileSync(path.resolve(here,name),"utf8");
const sha=data=>createHash("sha256").update(data).digest("hex");
const exact=(actual,expected,label)=>{
  if(actual!==expected)throw Error(label+" differs");
};
const original=read("../forbidden/Seed2139.lean");
const negative=read("../forbidden/NegativeCheck.lean");
const previous=read("../forbidden/candidate.lean");
const helper=read("./MemoSegments.lean");
exact(sha(original),"684772af5346bbf7b90d79fe0dbce14f3df9142816f5e077be0eed66d7172e92","seed");
exact(sha(negative),"c6bb4eaabfab7054952de099c31a0e06fbb3929fdff8bc8e6b9932819843882f","missing diagram");
exact(sha(previous),"7bbbb8a92f8df9682938085091bce9b3bf3b6e2f5c92ece1bbe596599d3b2c80","earlier complete candidate");
exact(sha(helper),"099cde66675d383525169628f7d34c5ad12027a3921cc290288c9e0654a13516","generic composition");
const edgeText=negative.match(/def edges : List \(Nat × Nat\) := \[([^\n]+)\]/)[1];
const missingEdges=Array.from(edgeText.matchAll(/\((\d+), (\d+)\)/g),m=>[Number(m[1]),Number(m[2])]);
if(missingEdges.length!==13)throw Error("wrong excluded graph");

function segmentTrace(boards,missingEdges) {
  const offsets=[0];
  for(const {g} of boards) {
    const degrees=g.map(row=>{
      let degree=0;
      while(row){row&=row-1;degree++;}
      return degree;
    });
    const high=degrees.reduce((mask,d,i)=>d>=4?mask|(1<<i):mask,0);
    const closes=missingEdges.every(([u,v])=>(g[u]&(1<<v))!==0)||
      g.some((row,u)=>degrees[u]>=4&&(row&high)!==0);
    const choices=degrees.filter((d,i)=>d<(i<2?2:3)).length;
    const width=closes||choices<=1?0:32-Math.clz32(choices-1);
    offsets.push(offsets.at(-1)+width);
  }
  const work=boards.map(({g,depth},i)=>{
    let end=i+1;
    while(end<boards.length&&boards[end].depth>depth)end++;
    let bits=0n;
    for(let v=0;v<g.length;v++)bits|=BigInt(g[v])<<BigInt(22*v);
    return {i,end,head:offsets[i],after:offsets[i+1],tail:offsets[end],
      fuel:11-depth,board:"⟨"+g.length+", 0x"+bits.toString(16)+"⟩",children:[]};
  });
  for(const item of work){
    for(let j=item.i+1;j<item.end;j=work[j].end)item.children.push(j);
    if(item.children.some((j,index)=>work[j].head!==(index?work[item.children[index-1]].tail:item.after)))
      throw Error("discontinuous child cursor at "+item.i);
    if(item.children.length&&work[item.children.at(-1)].tail!==item.tail)
      throw Error("last child cursor differs at "+item.i);
  }
  if(work[0].end!==803||work[0].tail!==2381||offsets.length!==804)throw Error("unexpected root trace");
  return work;
}

function seedParts(original,segments,leafLimit) {
 const taken=[];function descend(index){const row=segments[index];if(row.end-index>leafLimit)row.children.forEach(descend);taken.push(row)}
 descend(0);
 const option="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n";
 const marker="set_option maxRecDepth 100000 in";const i=original.indexOf(marker);if(i<0)throw Error("ground theorem not found");
 const pre=original.slice(0,i).replace("import OrientedMemo","import OrientedMemo\nimport MemoSegments");
 const finish=original.slice(original.indexOf("theorem checked :",i),original.indexOf(" := by\n  decide +kernel",i));
 if(!finish.startsWith("theorem checked :"))throw Error("public ground signature missing");
 const data=pre+"namespace Segments\n\ndef segmentProgram : Program Board (Nat → Nat) :=\n  base.closeWhen W402.Seeded.Negative2467.contains\n\n"+taken.map(r=>`def board${r.i} : Board := ${r.i===0?"root":r.board}`).join("\n")+"\n";
 const items=[];
 for(const row of taken){const {i,end,head,after,tail,fuel,children}=row,state0=`⟨${i}, ${head}, .empty⟩`,state1=`⟨${end}, ${tail}, .empty⟩`,name=`visit${i}`,claim=`segmentProgram.visit ${fuel} board${i} ${state0} = some ${state1}`;let source;
 if(end-i<=leafLimit){source=option+`theorem ${name} :\n    ${claim} := by\n  apply W402.MemoSegments.endsAt_sound\n  decide +kernel\n`;}
 else{const kids='['+children.map(j=>"board"+j).join(", ")+']',fold=children.reduceRight((tail,child)=>`(W402.MemoSegments.forest_cons visit${child} ${tail})`,"rfl");source=option+`theorem split${i} : W402.MemoSegments.splitMatches\n    (segmentProgram.decode board${i} ${i} ${head}) ${kids} ${after} = true := by\n  decide +kernel\n\ntheorem ${name} :\n    ${claim} :=\n  W402.MemoSegments.visit_split segmentProgram ${fuel-1} board${i} ${i} ${head} ${after}\n    ${kids} ${state1}\n    (W402.MemoSegments.splitMatches_sound _ _ _ split${i}) rfl\n    ${fold}\n`;}
 items.push({i,end,head,after,tail,fuel,children:end-i<=leafLimit?[]:children,source});
 }
 const ending="end Segments\n\n"+finish+" := by\n  change Segments.segmentProgram.check 10 root 803 2381 = true\n  rw [Program.check, Segments.visit0]\n\nend W402.Seeded.Diagram2139\n\n#print axioms W402.Seeded.Diagram2139.checked\n";
 return {data,items,ending,source:[data,...items.map(x=>x.source),ending].join("\n")};
}

function kernelParts(parts) {
  const namespace="W402.Seeded.Diagram2139";
  const data=parts.data.replace("import OrientedMemo","import ComputeMemo")+
    "\nend Segments\nend "+namespace+"\n";
  const packaged=[{name:"SegmentData",source:data,exports:[],
    imports:["ComputeMemo","MemoSegments","CloseWhen","NegativeCheck"],work:0,indices:[]}];
  const groupOf=new Map();
  let current=[],totalWork=0;
  function flush(){
    if(!current.length)return;
    const name="Segment"+String(packaged.length).padStart(2,"0");
    const external=new Set(["SegmentData"]);
    const same=new Set(current.map(row=>row.i));
    for(const row of current)for(const child of row.children){
      if(!same.has(child)){
        const dependency=groupOf.get(child);
        if(!dependency)throw Error("missing earlier subtree "+child);
        external.add(dependency);
      }
    }
    const imports=[...external],exports=[];
    for(const row of current){
      if(row.children.length)exports.push(namespace+".Segments.split"+row.i);
      exports.push(namespace+".Segments.visit"+row.i);
      groupOf.set(row.i,name);
    }
    const source=imports.map(dep=>"import "+dep).join("\n")+"\n\nnamespace "+namespace+".Segments\n"+
      "open W402.GrowthProgram W402.ConcreteMemo W402.MemoProof\n\n"+
      current.map(row=>row.source).join("\n")+"\nend "+namespace+".Segments\n\n"+
      exports.map(declaration=>"#print axioms "+declaration).join("\n")+"\n";
    packaged.push({name,source,exports,imports,work:totalWork,indices:current.map(row=>row.i)});
    totalWork=0;current=[];
  }
  for(const row of parts.items){
    const cost=row.children.length?1:row.end-row.i;
    if(totalWork+cost>48)flush();
    current.push(row);totalWork+=cost;
  }
  flush();
  const last=groupOf.get(0);
  const source="import "+last+"\n\nnamespace "+namespace+"\n"+
    "open W402.GrowthProgram W402.ConcreteMemo W402.MemoProof\n\n"+
    parts.ending.replace(/^end Segments\n\n/,"");
  packaged.push({name:"SegmentFinal",source,exports:[namespace+".checked"],imports:[last],work:0,indices:[]});
  if(packaged.reduce((n,part)=>n+part.work,0)!==803)throw Error("incomplete original graph traversal");
  return packaged;
}

function degreeBenchmark(sources) {
  function declaration(original,name){
    const pattern=new RegExp("^def "+name+"(?=\\s|:)","m");
    const first=original.search(pattern);
    if(first<0)throw Error("missing source declaration "+name);
    const lines=original.slice(first).split("\n");
    let take=lines.length;
    for(let line=1;line<lines.length;line++){
      if(/^(?:(?:private |noncomputable )*(?:theorem|def|abbrev|structure|inductive)|namespace |end(?: |$)|open |variable |#|\/--|\/-!)/.test(lines[line])){
        take=line;break;
      }
    }
    return lines.slice(0,take).join("\n").trimEnd()+"\n";
  }
  const layout=[
    ["PrunedBundles","initialLabels"],["PrunedBundles","prunedLabels"],["GuardedBundles","guardedChildren"],
    ...["highPair","deficient","splitAt","branch"].map(name=>["ConcreteMemo",name]),
    ...["readReference","orientedDecode","orientedProgram"].map(name=>["OrientedMemo",name])
  ];
  const imports=["SegmentData","CheckFastBoardDegrees"];
  const namespace="W402.PackedDegreeSample";
  let program=imports.map(x=>"import "+x).join("\n")+"\n\nnamespace "+namespace+"\n"+
    "open W402.GrowthProgram W402.GrowthProgram.NeighborBundles W402.EndpointMasks W402.MemoProof W402.PackedMemo\n\n";
  for(const [module,name] of layout)program+=declaration(sources[module],name)+"\n";
  program+="def program : Program Board (Nat → Nat) :=\n"+
    "  let base : Program Board (Nat → Nat) :=\n"+
    "    {orientedProgram (fun _ => false) W402.Seeded.Diagram2139.includeLong\n"+
    "      W402.Seeded.Diagram2139.pivotWord W402.Seeded.Diagram2139.noReference with\n"+
    "        embeds := fun _ _ _ => false}\n"+
    "  base.closeWhen W402.Seeded.Negative2467.contains\n\nend "+namespace+"\n";
  const result=[{name:"DegreeSampleProgram",source:program,imports,exports:[]}];
  for(const [name,p] of [["Direct","W402.Seeded.Diagram2139.Segments.segmentProgram"],["Packed",namespace+".program"]]){
    const module="DegreeSample"+name;
    const source="import DegreeSampleProgram\n\nnamespace "+namespace+"\n\n"+
      "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"+
      "theorem checked"+name+" : W402.MemoSegments.endsAt\n"+
      "    ("+p+".visit 6 W402.Seeded.Diagram2139.Segments.board4 ⟨4, 12, .empty⟩) 27 84 = true := by\n"+
      "  decide +kernel\n\nend "+namespace+"\n\n#print axioms "+namespace+".checked"+name+"\n";
    result.push({name:module,source,imports:["DegreeSampleProgram"],exports:[namespace+".checked"+name]});
  }
  return result;
}

const rows=segmentTrace(verifiedBoards,missingEdges);
const segments=seedParts(original,rows,24);
exact(segments.source,read("./Seed2139.lean"),"all segmented proof declarations");
const clean=source=>source.split(/\r?\n/).filter(line=>!line.startsWith("import ")&&!line.startsWith("#print axioms "))
  .join("\n").trim().replaceAll("/-!","/-");
const oldBody=clean(original);
exact(previous.split(oldBody).length,2,"unique earlier seed");
const candidate=repairMask(previous.replace(oldBody,clean(helper)+"\n\n"+clean(segments.source)));
exact(candidate,read("./candidate.lean"),"complete upstream file");
const proofManifest=JSON.parse(read("./manifest.json"));
exact(sha(candidate),proofManifest.sha256,"upstream content digest");
exact(Buffer.byteLength(candidate),proofManifest.bytes,"upstream content bytes");
for(const entry of proofManifest.modules){
  const raw=readFileSync(path.join(worker,entry.path));
  exact(sha(raw),entry.sha256,entry.path);
  exact(raw.length,entry.bytes,entry.path+" bytes");
}
const parts=kernelParts(segments),expected=JSON.parse(read("./parts.json"));
const actual=parts.map(({source,...part})=>({...part,sha256:sha(source),bytes:Buffer.byteLength(source)}));
exact(JSON.stringify(actual),JSON.stringify(expected),"ordered module identities");
if(process.argv.length>2){
  if(process.argv.length!==4||process.argv[2]!=="--stage")throw Error("usage: node reproduce.mjs [--stage DIRECTORY]");
  const stage=path.resolve(process.argv[3]),inputsPath=path.join(stage,"local-balls/kernel-inputs.json");
  const inputs=JSON.parse(readFileSync(inputsPath,"utf8"));
  delete inputs.ComputeSeed2139;
  const dest=path.join(stage,"segments");
  mkdirSync(dest,{recursive:true});
  writeFileSync(path.join(dest,"MemoSegments.lean"),helper);
  inputs.MemoSegments={path:"segments/MemoSegments.lean",sha256:sha(helper),
    imports:["EndpointProgram","MemoResult"],
    exports:["splitMatches_sound","endsAt_sound","forest_cons","visit_split"].map(x=>"W402.MemoSegments."+x)};
  for(const part of parts){
    const name=part.name+".lean",where="segments/"+name;
    writeFileSync(path.join(dest,name),part.source);
    inputs[part.name]={path:where,sha256:sha(part.source),imports:part.imports,exports:part.exports,timeout_seconds:900};
  }
  const bridge=read("../../unseeded-pair/memo/degree/FastBoardDegrees.lean");
  exact(sha(bridge),"f6d0f204e1704e3480e3cb9ba9f3f021c545373b739d86a0aee89026e25bf952","original graph degree bridge");
  const probe=bridge.replace("import EndpointInstantiation","import ComputeMemo");
  writeFileSync(path.join(dest,"CheckFastBoardDegrees.lean"),probe);
  inputs.CheckFastBoardDegrees={path:"segments/CheckFastBoardDegrees.lean",sha256:sha(probe),
    imports:["PackedDegrees","ComputeMemo"],
    exports:["boardDegree_eq","flagsMask_member","intersects_flags","saturatedWith_eq"].map(x=>"W402.GrowthProgram.FastDegrees."+x)};
  const profile=JSON.parse(read("./degree-benchmark.json")),sources={};
  for(const entry of profile.source_modules){
    const raw=readFileSync(path.join(worker,entry.path));
    exact(sha(raw),entry.sha256,entry.path);
    exact(raw.length,entry.bytes,entry.path+" bytes");
    sources[entry.name]=raw.toString("utf8");
  }
  const measured=degreeBenchmark(sources);
  for(const [i,part] of measured.entries()){
    exact(sha(part.source),profile.generated[i].sha256,part.name);
    exact(Buffer.byteLength(part.source),profile.generated[i].bytes,part.name+" bytes");
    writeFileSync(path.join(dest,part.name+".lean"),part.source);
    inputs[part.name]={path:"segments/"+part.name+".lean",sha256:sha(part.source),imports:part.imports,
      exports:part.exports,timeout_seconds:900};
  }
  writeFileSync(inputsPath,JSON.stringify(inputs,null,2)+"\n");
}
console.log(JSON.stringify({source_sha256:sha(candidate),source_bytes:Buffer.byteLength(candidate),
  modules:parts.length,ground_subtrees:80,checked_splits:26,retained_visits:803,final_cursor:2381}));
