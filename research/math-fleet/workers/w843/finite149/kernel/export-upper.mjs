import {mkdirSync, readFileSync, writeFileSync} from "node:fs";
import {join} from "node:path";
import {createHash} from "node:crypto";
import {checkPiece} from "../check-piece.mjs";

function renderPhase(primes, plan, certificates, phase, chunkSize = 8) {
  const namespace = "Fleet687.Exact149";
  const files = {}, audit = {};
  const identifier = values => values.join("_");
  const labelOf = values => values.slice(1).join("-");
  const pairs = values => "[" + values.map(([a,b]) => "(" + a + ", " + b + ")").join(", ") + "]";
  const profile = values => pairs(values.map((r,j) => [primes[j],r]).reverse());
  const statement = values => "BlockedFromPrimes spec " + profile(values);
  const nameOf = values => "blocked_" + identifier(values);
  function save(name, imports, body, names) {
    files[name] = ["prelude", ...imports.map(i => "import " + i), "", "namespace " + namespace,
      "", "open Fleet687.Weighted", "", "set_option Elab.async false", "set_option maxRecDepth 100000",
      "set_option maxHeartbeats 0", "", ...body, "", "end " + namespace,
      ...names.map(n => "#print axioms " + namespace + "." + n), ""].join("\n");
    audit[name] = names.map(n => namespace + "." + n);
  }
  function splitBody(values, childNames) {
    const p = primes[values.length];
    if (childNames.length !== p) throw new Error("incomplete residue split");
    let cases = "(fun i : Fin 0 => Fin.elim0 i)";
    for (const name of [...childNames].reverse()) cases = "(Fin.cases " + name + " " + cases + ")";
    return ["theorem " + nameOf(values) + " : " + statement(values) + " :=",
      "  blockedFromPrimes_of_all_residues " + profile(values) + " " + p + " (by decide)",
      "    " + cases, ""];
  }
  save("Spec149", ["WeightedCover"], ["def spec : Spec := ⟨[" + primes.join(", ") + "], 432, 8⟩"], []);
  const targets = Array.from({length: 11}, (_,r) => [...phase,r]);
  const requirements = targets.map(v => {
    const label = labelOf(v);
    if (plan.representatives.includes(label)) return {label, source:label};
    const t = plan.transports.find(row => row.target === label);
    if (!t) throw new Error("missing phase transport: " + label);
    return t;
  });
  const roots = [];
  for (const label of new Set(requirements.map(t => t.source))) {
    const data = certificates[label];
    if (!data || labelOf(data.profile) !== label) throw new Error("missing certificate: " + label);
    const stem = "P149_" + identifier(data.profile);
    const leaves = [], joins = [], covered = new Set();
    function visit(node, values) {
      const name = nameOf(values);
      if (covered.has(name)) throw new Error("duplicate decision node");
      covered.add(name);
      if (node.type === "weights") {
        const sample = "weights_" + identifier(values);
        const cap = "caps_" + identifier(values);
        const bounds = primes.slice(values.length).map(p => {
          const columns = Array(p).fill(0);
          for (const [site,w] of node.sites) columns[site % p] += w;
          return [p,Math.max(...columns)];
        });
        leaves.push({name,lines:["private def " + sample + " : Profile := " + pairs(node.sites),
          "private def " + cap + " : Profile := " + pairs(bounds),
          "theorem " + name + " : " + statement(values) + " :=",
          "  blockedFromPrimes_of_leaf (spec := spec) " + profile(values) + " " + sample + " " + cap,
          "    (leafOK_of_bucketOK (spec := spec) " + profile(values) + " " + sample + " " + cap +
            " (by decide +kernel))",""]});
        return name;
      }
      const p = primes[values.length];
      if (node.prime !== p || node.children.length !== p) throw new Error("malformed sequential tree");
      const children = node.children.map((child,r) => visit(child, [...values,r]));
      joins.push({name,lines:splitBody(values,children)});
      return name;
    }
    visit(data.tree, data.profile);
    const pieces = [];
    for (let lo=0; lo<leaves.length; lo+=chunkSize) {
      const block = leaves.slice(lo,lo+chunkSize), file = stem + "_L" + String(lo/chunkSize).padStart(3,"0");
      save(file, ["Spec149"], block.flatMap(x=>x.lines), block.map(x=>x.name));
      pieces.push(file);
    }
    const root = stem + "_Root";
    save(root, ["Init.Data.Fin.Lemmas",...pieces], joins.flatMap(x=>x.lines), joins.map(x=>x.name));
    roots.push(root);
  }
  const finalRows = [], extra = [];
  for (const t of requirements) {
    if (t.source === (t.target ?? t.label)) continue;
    const src = [0,...t.source.split("-").map(Number)], dst = [0,...t.target.split("-").map(Number)];
    const move = t.sign === 1 ? (t.shift >= 0 ? "n + "+t.shift : "n - "+(-t.shift)) : t.shift+" - n";
    const back = t.sign === 1 ? (t.shift >= 0 ? "r + p - "+t.shift+" % p" : "r + "+(-t.shift)) : t.shift+" + p - r";
    const bind = t.sign === 1 && t.shift < 0 ? "_p" : "p";
    const transfer = "transfer_" + identifier(dst);
    finalRows.push("theorem " + transfer + " : TransportOK spec " + profile(src) + " " + profile(dst),
      "    (fun n => " + move + ") (fun " + bind + " r => " + back + ") = true := by decide +kernel", "",
      "theorem " + nameOf(dst) + " : " + statement(dst) + " :=",
      "  blocked_of_transport " + transfer + " " + nameOf(src),"");
    extra.push(transfer,nameOf(dst));
  }
  finalRows.push(...splitBody(phase, targets.map(nameOf)));
  const final = "Seven149_" + identifier(phase);
  save(final,["Transport","Init.Data.Fin.Lemmas",...roots],finalRows,[...extra,nameOf(phase)]);
  return {files,audit,final,required_sources:requirements.map(t=>t.source)};
}
function alignmentSeven(plan,witness) {
 const {cutoff,width,fixed_primes,representatives,transports}=plan;
 if(cutoff!==witness.cutoff||width!==witness.length+1||fixed_primes.join(",")!=="2,3,5,7"||representatives.length!==19||transports.length!==86)throw Error("incorrect witness or alignment plan");
 const ns="Fleet687.Exact"+cutoff;
 const make=(stem,deps,parts)=>["prelude",...deps.map(x=>"import "+x),"","namespace "+ns,"","open Fleet687.Weighted","","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 0","",...parts,"","end "+ns,""].join("\n");
 const labels=new Set(),files={},audit={},mods=[];
 const add=(stem,deps,rows,names)=>{files[stem+".lean"]=make(stem,deps,rows);mods.push(stem);audit[stem]=names.map(s=>ns+"."+s)};
 const profile=rs=>"["+rs.map((r,i)=>"("+fixed_primes[i]+", "+r+")").reverse().join(", ")+"]";
 const split=k=>[0,...k.split("-").map(Number)],id=k=>k.replaceAll("-","_");
 const ps=witness.primes;
 const chunk=9,transportStems=[];
 for(let j=0;j<transports.length;j+=chunk){
   const stem="SevenMove"+cutoff+"_"+String(j/chunk).padStart(2,"0"),rows=[],names=[];
   for(const m of transports.slice(j,j+chunk)){
     const {source,target,sign,shift}=m;
     if(!representatives.includes(source)||representatives.includes(target)||labels.has(target))throw Error("duplicate or ineligible relation");
     labels.add(target);
     const name="transfer_"+id(target);names.push(name);
     const move=sign===1?(shift>=0?"n + "+shift:"n - "+(-shift)):shift+" - n";
     const back=sign===1?(shift>=0?"r + p - "+shift+" % p":"r + "+(-shift)):shift+" + p - r";
     rows.push("theorem "+name+" : TransportOK spec "+profile(split(source))+" "+profile(split(target)),
       "    (fun n => "+move+") (fun "+(sign===1&&shift<0?"_p":"p")+" r => "+back+") = true := by decide +kernel","","#print axioms "+name,"");
   }
   add(stem,["Transport","Spec"+cutoff],rows,names);transportStems.push(stem);
 }
 const n=k=>"blocked_"+id(k);
 const rows=["/-- An obstruction in each of the nineteen source classes rules out every even-normalized residue cover. -/","theorem even_of_sources"];
 for(const s of representatives)rows.push("    ("+n(s)+" : BlockedFromPrimes spec "+profile(split(s))+")");
 rows.push("    : BlockedFromPrimes spec [(2, 0)] := by");
 for(const m of transports)rows.push("  have "+n(m.target)+" : BlockedFromPrimes spec "+profile(split(m.target))+" :=","    blocked_of_transport transfer_"+id(m.target)+" "+n(m.source));
 const branch=(rs,p,children,name)=>{
   let cases="(fun i : Fin 0 => Fin.elim0 i)";
   for(const c of children.slice().reverse())cases="(Fin.cases "+c+" "+cases+")";
   if(children.length!==p)throw Error("incomplete children");
   rows.push("  "+(name?"have "+name+" : BlockedFromPrimes spec "+profile(rs)+" :=":"exact"),
    "    blockedFromPrimes_of_all_residues "+profile(rs)+" "+p+" (by decide)","      "+cases);
 };
 for(let b=0;b<3;b++){
   for(let c=0;c<5;c++)branch([0,b,c],7,Array.from({length:7},(_,r)=>n([b,c,r].join("-"))),"phase_"+b+"_"+c);
   branch([0,b],5,Array.from({length:5},(_,c)=>"phase_"+b+"_"+c),"phase_"+b);
 }
 branch([0],3,["phase_0","phase_1","phase_2"],null);
 rows.push("","#print axioms even_of_sources");
 add("SevenCases"+cutoff,["Init.Data.Fin.Lemmas",...transportStems],rows,["even_of_sources"]);
 if(labels.size+representatives.length!==105)throw Error("incomplete residue partition");
 return {files,modules:mods,contract:audit};
}
const target = process.argv[2];
if (!target) throw new Error("expected an output directory");
const read = file => readFileSync(new URL("../" + file,import.meta.url));
const witness = JSON.parse(read("witness149.json"));
const registry = JSON.parse(read("sealed.json"));
const certificates = {};
for (const [key,row] of Object.entries(registry)) {
  const bytes = read(row.file);
  if (createHash("sha256").update(bytes).digest("hex") !== row.sha256) throw new Error("bad file checksum " + key);
  const data = JSON.parse(bytes);
  const result = checkPiece(data);
  if (result.fixed_residues.slice(1).join("-") !== key) throw new Error("incorrect residue label " + key);
  certificates[key] = data;
}
const result = renderPhase(witness.primes, JSON.parse(read("plan-eleven.json")), certificates, [0,0,1,6]);
const alignment = alignmentSeven(JSON.parse(read("plan-seven.json")),witness);
const files = {
  WeightedCover: read("../finite-next/WeightedCover.lean"),
  Transport: read("../finite-next/Transport.lean"),
  ...result.files,
  ...Object.fromEntries(Object.entries(alignment.files).map(([name,source])=>[name.replace(/\.lean$/,""),source])),
  Bounds149: read("kernel/Bounds149.lean"),
};
const expected = JSON.parse(read("kernel/upper-contract.json"));
const audited = Object.keys(expected.modules);
if (Object.keys(files).join("\n") !== audited.join("\n")) throw new Error("module order does not match original manifest");
if (new Set(Object.values(expected.modules).flatMap(meta=>meta.exports)).size !== expected.exports) throw new Error("declaration names are duplicated");
mkdirSync(target, {recursive: true});
for (const [name,source] of Object.entries(files)) {
  const meta = expected.modules[name];
  if (createHash("sha256").update(source).digest("hex") !== meta.sha256) throw new Error("source identity mismatch: "+name);
  writeFileSync(join(target,name+".lean"),source);
}
writeFileSync(join(target,"modules.txt"),audited.join("\n")+"\n");
writeFileSync(join(target,"declarations.json"),JSON.stringify(Object.fromEntries(audited.map(n=>[n,expected.modules[n].exports])),null,2)+"\n");
