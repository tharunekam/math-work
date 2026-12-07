import fs from "node:fs";
import path from "node:path";
import {createHash} from "node:crypto";

function generate(primary) {
  const files = {};
  const prefix = "namespace Erdos132.TwelveSingleton\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n";
  const suffix = "\nend Erdos132.TwelveSingleton\n";
  const pad = i => String(i).padStart(2,"0");
  const literal = list => "[" + list.join(",") + "]";
  const indent = value => value.split("\n").map(s => "  "+s).join("\n");
  const dump = c => "⟨" + c.last + "," + literal(c.sig) + "," + literal(c.rim) + "⟩";
  const origin = q => "⟨" + q.card + "," + q.omit + "," + literal(q.marks) + "⟩";
  const audits = names => names.map(n => "#print axioms Erdos132.TwelveSingleton."+n).join("\n")+"\n";
  function cards(n) {
    return Object.entries(primary.cards[n]).flatMap(([tag,rows]) => rows.map(([sig,word]) => {
      if (!["012323","012324"].includes(tag)) throw Error("invalid frame");
      return {last:Number(tag.at(-1)), sig, rim:[...word].map(Number)};
    }));
  }
  function key(c) {
    let value=BigInt(c.last);
    for (const s of c.sig) value=value*625n+BigInt(s);
    for (const h of c.rim) value=value*5n+BigInt(h);
    return value;
  }
  function hue(c,i,j) {
    const a=Math.min(i,j), b=Math.max(i,j);
    return c.rim[b*(b-1)/2+a];
  }
  function corners(n) {
    return [3,2,1,0].map(i=>Math.floor(n/(5**i))%5);
  }
  const inputs=cards("11");
  const buckets=cards("10").map(c=>({c, entries:[], key:key(c)}));
  const dictionary=new Map(buckets.map(b=>[b.key,b]));
  if (inputs.length!==123 || dictionary.size!==450) throw Error("unexpected basis");
  for (const [card,c] of inputs.entries()) for(let omit=0;omit<7;omit++) {
    const keep=[0,1,2,3,4,5,6].filter(i=>i!==omit);
    const face={last:c.last, sig:keep.map(i=>c.sig[i]),
      rim:keep.flatMap(j=>keep.filter(i=>i<j).map(i=>hue(c,i,j)))};
    const marks=corners(c.sig[omit]).concat(keep.map(j=>hue(c,omit,j)));
    const b=dictionary.get(key(face));
    if (!b || JSON.stringify(b.c)!==JSON.stringify(face)) throw Error("face mismatch");
    if (b.entries.some(e=>e.marks.join("")===marks.join(""))) throw Error("profile repeated");
    b.entries.push({card,omit,marks});
  }
  buckets.sort((a,b)=>a.key<b.key?-1:1);
  const hist={};
  for(const b of buckets) {
    const old=[0,1,2,3,2,b.c.last,...b.c.sig.flatMap(corners),...b.c.rim];
    if(old.length!==45) throw Error("wrong core size");
    for(let i=0;i<b.entries.length;i++) for(let j=i+1;j<b.entries.length;j++) {
      const counts=Array(6).fill(0);
      for(const h of [...old,...b.entries[i].marks,...b.entries[j].marks,5]) counts[h]++;
      if(counts.filter(n=>0<n&&n<=12).length!==4)throw Error("incorrect rare count");
      const k=counts.sort((a,b)=>a-b).join(",");
      hist[k]=(hist[k]||0)+1;
    }
  }
  function chunks(xs,size) {
    const out=[];
    for(let i=0;i<xs.length;i+=size)out.push(xs.slice(i,i+size));
    return out;
  }
  function foldTree(xs,leaf,node,lo=0,hi=xs.length) {
    if(hi-lo===1)return leaf(xs[lo]);
    const middle=Math.floor((lo+hi)/2);
    return node(xs[middle],foldTree(xs,leaf,node,lo,middle),foldTree(xs,leaf,node,middle,hi));
  }
  const treeNode=(b,l,r)=>"(.fork "+b.key+"\n"+indent(l)+"\n"+indent(r)+")";
  const ip=chunks(inputs,8), bp=chunks(buckets,15);
  const nameInput=i=>"inputPage"+pad(i), nameBucket=i=>"bucketPage"+pad(i);
  let text="import TwelveSingletonCore\n\n"+prefix;
  for(const [i,ls] of ip.entries()) {
    text+="def "+nameInput(i)+" : List Card := [\n  "+ls.map(dump).join(",\n  ")+"\n]\n\n";
  }
  text+="def inputs : List Card :=\n  "+ip.map((_,i)=>nameInput(i)).join(" ++\n  ")+"\n\n";
  text+="theorem source_size : inputs.length=123 := by decide +kernel\n";
  text+="theorem source_distinct : inputs.Nodup := by decide +kernel\n";
  files.TwelveSingletonInputs=text+suffix+audits(["source_size","source_distinct"]);
  const pageIds=[];
  for(const [i,ls] of bp.entries()){
    const name=nameBucket(i), mod="TwelveSingletonBuckets"+pad(i);
    const body=foldTree(ls,b=>"(.leaf ⟨"+dump(b.c)+","+literal(b.entries.map(origin))+"⟩)",treeNode);
    const stats=ls.reduce(([a,b,c,d],bucket)=>{
      const k=bucket.entries.length;
      return [a+1,b+k,c+k*(k+1)/2,d+k*(k-1)/2];
    },[0,0,0,0]);
    const ok="checked"+pad(i),stat="stats"+pad(i);
    files[mod]="import TwelveSingletonInputs\n\n"+prefix+"def "+name+" : Tree :=\n"+indent(body)+"\n\n"+
      "theorem "+ok+" : "+name+".checked inputs=true := by decide +kernel\n"+
      "theorem "+stat+" : "+name+".stats=⟨"+stats.join(",")+"⟩ := by decide +kernel\n"+suffix+audits([ok,stat]);
    pageIds.push({key:ls[0].key,name,mod,ok,stat});
  }
  text=pageIds.map(b=>"import "+b.mod).join("\n")+"\n\n"+prefix;
  text+="def index : Tree :=\n"+indent(foldTree(pageIds,b=>b.name,treeNode))+"\n\n";
  const treeCheck=foldTree(pageIds,b=>b.name+".checked inputs",(_,l,r)=>"("+l+" && "+r+")");
  const treeStats=foldTree(pageIds,b=>b.name+".stats",(_,l,r)=>"(Stats.plus "+l+" "+r+")");
  text+="theorem reverseChecked : index.checked inputs=true := by\n  change "+treeCheck+"=true\n  rw ["+pageIds.map(b=>b.ok).join(",")+"]\n\n";
  text+="theorem exactStats : index.stats=⟨450,861,1305,444⟩ := by\n  change "+treeStats+"=_\n  rw ["+pageIds.map(b=>b.stat).join(",")+"]\n";
  files.TwelveSingletonIndex=text+suffix+audits(["reverseChecked","exactStats"]);
  const forwards=[];
  for(const [i]of ip.entries()){
    const name="forwardPage"+pad(i),mod="TwelveSingletonForward"+pad(i);
    files[mod]="import TwelveSingletonIndex\n\n"+prefix+"theorem "+name+" : "+nameInput(i)+".all (cardCheck index)=true := by decide +kernel\n"+suffix+audits([name]);
    forwards.push({name,mod});
  }
  text=forwards.map(f=>"import "+f.mod).join("\n")+"\n\n"+prefix;
  text+="theorem forwardChecked : inputs.all (cardCheck index)=true := by\n  simp only [inputs,List.all_append,"+forwards.map(f=>f.name).join(",")+",Bool.and_self]\n\n";
  text+="theorem all_861_faces {c : Card} (hc : c∈inputs) {i : Nat} (hi : i<7) :\n    let b := index.lookup (routeKey (face c i))\n    b.core=face c i ∧ profile c i∈b.profiles := face_binding forwardChecked hc hi\n\n";
  text+="theorem all_profile_origins (k : Nat) {o : Origin} (seen : o∈(index.lookup k).origins) :\n    let c := inputs.getD o.card default\n    o.card<inputs.length ∧ o.omit<7 ∧ face c o.omit=(index.lookup k).core ∧ profile c o.omit=o.marks :=\n  origin_binding reverseChecked k seen\n\n";
  text+="theorem every_compatible_distinct_join {c d : Card} (hc : c∈inputs) (hd : d∈inputs)\n    {i j : Nat} (hi : i<7) (hj : j<7) (same : face c i=face d j) (different : profile c i≠profile d j) :\n    rareCount (face c i) (profile c i) (profile d j)=4 :=\n  (compatible_data forwardChecked reverseChecked hc hd hi hj same different).2.2\n\n";
  text+="theorem catalogue_counts : inputs.length=123 ∧ inputs.length*7=861 ∧ index.stats=⟨450,861,1305,444⟩ := by\n  refine ⟨source_size,?_,exactStats⟩\n  rw [source_size]\n";
  files.TwelveSingletonComplete=text+suffix+audits(["all_861_faces","all_profile_origins","every_compatible_distinct_join","catalogue_counts"]);
  return {files,hist};
}

const [source,out] = process.argv.slice(2);
const bytes = fs.readFileSync(source);
const digest = createHash("sha256").update(bytes).digest("hex");
if (digest !== "12fce913b52779c5ce843586ebb4b8e3d138ce76efd13f6a37f35b9c83fe666c") throw Error("unrecognized source deck");
const {files,hist}=generate(JSON.parse(bytes));
fs.mkdirSync(out,{recursive:true});
for (const [name,text] of Object.entries(files)) fs.writeFileSync(path.join(out,name+".lean"),text);
console.log(JSON.stringify({sha256:digest,histograms:hist}));
