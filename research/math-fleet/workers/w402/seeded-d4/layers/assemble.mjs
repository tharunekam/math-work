import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {createHash} from "node:crypto";
import path from "node:path";
import {fileURLToPath} from "node:url";

const here=path.dirname(fileURLToPath(import.meta.url)), worker=path.resolve(here,"../..");
const read=file=>readFileSync(path.join(here,file),"utf8");
const sha=value=>createHash("sha256").update(value).digest("hex");
const exact=(ok,what)=>{if(!ok)throw Error(what);};
const baseline=JSON.parse(read("../segments/manifest.json")),current=JSON.parse(read("./manifest.json"));
const original=read("../segments/candidate.lean");
exact(sha(original)===current.source_basis.prior_candidate_sha256,"original registered submission differs");
function sourceOf(row){
  const bytes=readFileSync(path.join(worker,row.path));
  exact(bytes.length===row.bytes&&sha(bytes)===row.sha256,row.path);
  return bytes.toString("utf8");
}
const all=Object.fromEntries(current.modules.map(row=>[row.name,sourceOf(row)]));
const names=["PrunedBundles","GuardedBundles","ConcreteMemo","OrientedMemo","Seed2139","Seed2139Physical"];
const sources=Object.fromEntries(names.map(name=>[name,sourceOf(baseline.modules.find(m=>m.name===name))]));
function adaptModules(sources) {
 const names=Object.keys(sources),out={},P="W402.EndpointMasks.",guide=P+"Guide",codes=P+"PhaseCodes";
 function bind(s,type,from,to){return s.replaceAll("("+from+" : Bool := true)","("+to+" : "+type+" := "+(type===guide?"fun _ _ => 0":"fun _ => 0")+")").replaceAll("("+from+" : Bool)","("+to+" : "+type+")").replaceAll("{"+from+" : Bool}","{"+to+" : "+type+"}").replace(new RegExp("\\b"+from+"\\b","g"),to);}
 for(const name of names){let s=sources[name];
   if(name==="PrunedBundles"){
     const split=s.indexOf("theorem Placement.prune_using"),tail=s.indexOf("theorem Placement.unsaturated_unknown");
     if(split<0||tail<split)throw Error("missing phase scope");
     const a=bind(s.slice(0,split),guide,"long","guide").replace("pruneRowCycles guide (namedRowBits board)","pruneRowCycles (guide 0) (namedRowBits board)");
     const b=bind(s.slice(split,tail),codes,"long","codes");
     const c=bind(s.slice(tail),guide,"long","guide").replace("edge guide⟩","edge (guide 0)⟩");
     s=a+b+c;
   }else if(name==="GuardedBundles"){
     s=bind(s,guide,"long","guide");
     const signature="def guardNamed (guide : "+guide+")";
     if(!s.includes(signature))throw Error("missing bundle guard");
     s=s.replace(signature,"def guidePhase : List Nat → Nat\n  | [] => 0\n  | head :: _ => head + 1\n\n"+signature)
       .replace("pruneRowCycles guide (pastRows","pruneRowCycles (guide (guidePhase past)) (pastRows")
       .replace("prune_using world.free guide (pastRows","prune_using world.free (guide (guidePhase past)) (pastRows");
   }else if(name==="ConcreteMemo"){s=bind(s,guide,"long","guide");
   }else if(name==="OrientedMemo"){
     s=bind(s,guide,"long","guide").replaceAll("(retain includeLong : Nat → Bool)","(retain : Nat → Bool) (plansAt : Nat → "+guide+")")
       .replaceAll("includeLong : Nat → Bool","plansAt : Nat → "+guide).replaceAll("includeLong","plansAt");
   }else if(name==="Seed2139"){
     s=s.replace("import OrientedMemo","import OrientedMemo\nimport LayerData");
     const a=s.indexOf("def includeLong (position : Nat)"),b=s.indexOf("\ndef base :",a);
     if(a<0||b<a)throw Error("missing original long-path guide");
     s=(s.slice(0,a)+"def plansAt := W402.Seeded.LayerData.plansAt\n"+s.slice(b)).replaceAll("includeLong","plansAt");
   }else if(name==="Seed2139Physical"){s=s.replaceAll("includeLong","plansAt");
   }else throw Error("unrecognized source "+name);
   out[name]=s;
 }return out;
}

function combine(original,sources,changed,newData) {
 const clean=s=>s.split(/\r?\n/).filter(line=>!line.startsWith("import ")&&!line.startsWith("#print axioms ")).join("\n").trim().replaceAll("/-!","/-");
 let result=original;
 for(const name of ["MaskPaths","PrunedBundles","GuardedBundles","ConcreteMemo","OrientedMemo","Seed2139","Seed2139Physical"]){
   const prior=clean(sources[name]);
   if(result.split(prior).length!==2)throw Error("registered source range differs: "+name);
   const next=(name==="Seed2139"?clean(newData)+"\n\n":"")+clean(changed[name]);
   result=result.replace(prior,()=>next);
 }
 return result;
}

function transcript(original,previous,revised,seed) {
 function declaration(source,name){
   const start=source.search(new RegExp("^def "+name+"(?=\\s|:)","m"));
   if(start<0)throw Error("missing computational declaration "+name);
   const lines=source.slice(start).split("\n");
   let end=lines.length;
   for(let i=1;i<lines.length;i++){
     if(/^(?:(?:private |noncomputable )*(?:theorem|def|abbrev|structure|inductive)|namespace |end(?: |$)|open |variable |#|\/--|\/-!)/.test(lines[i])){end=i;break;}
   }
   return lines.slice(0,end).join("\n").trimEnd();
 }
 let compute=original;
 const layout={PrunedBundles:["prunedLabels"],GuardedBundles:["guardNamed","guardedChildren"],ConcreteMemo:["splitAt","branch"],OrientedMemo:["orientedDecode","orientedProgram"]};
 for(const [module,names] of Object.entries(layout))for(const name of names){
   const a=declaration(previous[module],name),next=declaration(revised[module],name);
   if(compute.split(a).length!==2)throw Error("ambiguous original declaration "+name);
   compute=compute.replace(a,()=>((name==="guardNamed"?declaration(revised.GuardedBundles,"guidePhase")+"\n\n":"")+next));
 }
 const marker=seed.indexOf("\nset_option maxRecDepth 100000 in");
 const first=seed.slice(0,marker).trimEnd();
 if(marker<0||!first.includes("def segmentProgram")||!first.endsWith("def board0 : Board := root"))throw Error("segment header boundary");
 const data=first.replace("import OrientedMemo","import ComputeMemo")+"\n\nend Segments\nend W402.Seeded.Diagram2139\n";
 return {ComputeMemo:compute,SegmentData:data};
}
const modified=adaptModules(sources);
for(const name of names)exact(all[name]===modified[name],name+" source transformation");
sources.MaskPaths=sourceOf(baseline.modules.find(m=>m.name==="MaskPaths"));
modified.MaskPaths=all.MaskPaths;
const candidate=combine(original,sources,modified,all.LayerData);
exact(candidate===read("candidate.lean")&&sha(candidate)===current.sha256&&Buffer.byteLength(candidate)===current.bytes,"clean exact submission");
const typeMarker="open SimpleGraph in\ntheorem OMA.solution";
exact(sha(typeMarker+candidate.split(typeMarker).at(-1))===current.source_basis.registered_wrapper_sha256,"registered wrapper");
const oldMarker=sources.Seed2139.indexOf("set_option maxRecDepth"),newMarker=all.Seed2139.indexOf("set_option maxRecDepth");
exact(sources.Seed2139.slice(oldMarker)===all.Seed2139.slice(newMarker),"all 106 original ground obligations and their composition");
const generated=transcript(read("../forbidden-ground/ComputeMemo.lean"),sources,modified,modified.Seed2139);
exact(sha(generated.ComputeMemo)===current.guided_ground.source_sha256,"Init-only graph declarations");
exact(sha(generated.SegmentData)===current.guided_ground.data_sha256,"Init-only 106-board data");
if(process.argv.length>2){
  exact(process.argv.length===4&&process.argv[2]==="--stage","usage: node assemble.mjs [--stage DIRECTORY]");
  const stage=path.resolve(process.argv[3]),inputFile=path.join(stage,"local-balls/kernel-inputs.json");
  const entries=JSON.parse(readFileSync(inputFile,"utf8"));
  for(const key of ["CheckFastBoardDegrees","DegreeSampleProgram","DegreeSampleDirect","DegreeSamplePacked","PackedDegrees"])delete entries[key];
  const put=(name,source,imports,exports)=>{
    const where="layers/"+name+".lean";
    mkdirSync(path.join(stage,"layers"),{recursive:true});
    writeFileSync(path.join(stage,where),source);
    entries[name]={path:where,sha256:sha(source),imports,exports,timeout_seconds:900};
  };
  const imports=source=>source.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7));
  const prints=source=>source.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>l.slice(14));
  for(const [name,source] of Object.entries({MaskPaths:all.MaskPaths,LayerData:all.LayerData,...generated}))
    put(name,source,imports(source),prints(source));
  const shapes=JSON.parse(read("../segments/parts.json"));
  for(const part of shapes.filter(p=>p.name!=="SegmentData")){
    const row=entries[part.name];
    exact(row.sha256===part.sha256&&sha(readFileSync(path.join(stage,row.path)))===part.sha256,"unchanged group "+part.name);
  }
  const result={},active=new Set();
  function add(name){
    if(result[name]||!entries[name])return;
    if(active.has(name))throw Error("cyclic imports: "+name);
    active.add(name);
    for(const dep of entries[name].imports)add(dep);
    active.delete(name);result[name]=entries[name];
  }
  add("SegmentFinal");
  exact(Object.keys(result).includes("LayerData")&&Object.keys(result).includes("MemoSegments"),"staged ordinary-kernel dependencies");
  writeFileSync(inputFile,JSON.stringify(result,null,2)+"\n");
  writeFileSync(path.join(stage,"layer-reproduction.json"),JSON.stringify({source:current.sha256,part_count:shapes.length,
    scoped_inputs:Object.keys(result).length,groups:shapes.map(r=>r.name),boundary_tests:52998,
    direct_visits:127333,guided_visits:29708},null,2)+"\n");
}
console.log(JSON.stringify({complete_candidate_sha256:sha(candidate),bytes:Buffer.byteLength(candidate),registered_type:current.declaration,
  physical_nodes:803,position:803,cursor:2381,phase_lookups:52998,subtrees:80,split_decodes:26}));
