import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { join } from "node:path";
import { createHash } from "node:crypto";
import { gunzipSync } from "node:zlib";

import { readPhysical, expandedEncoding } from "./physical_deletion_case.mjs";
import { validateGrowth } from "./physical_growth_case.mjs";
import { auditLean } from "./audit_saturated_source.mjs";

/** Recover the exact transition graph and replay every deletion or degree witness
 * directly from the compact growth source that is passed to the stock checker. */
function growthGeometry(source, original, distance) {
  const namespace = "Erdos64BoundedCycles.GrowthDistance"+distance;
  const start = source.indexOf("namespace "+namespace+"\n");
  const end = source.indexOf("end "+namespace+"\n",start);
  if (start<0 || end<start) throw Error("missing growth-distance certificate");
  const section = source.slice(start,end);
  const conclusion = section.match(/growth_search_conclude \(total := (\d+)\) \(root := (\d+)\)/);
  const total=Number(conclusion[1]), root=Number(conclusion[2]);
  if (root!==total-1) throw Error("unexpected root label");
  const mask = width => (1n<<BigInt(width))-1n;
  function literal(name) {
    const m=section.match(new RegExp("^private def "+name+" : ℕ := (0x[0-9a-f]+)$","m"));
    if(!m)throw Error("missing packed natural "+name);
    return BigInt(m[1]);
  }
  function lookup(name) {
    const data=literal(name+"Data");
    const m=section.match(new RegExp("private def "+name+" \\(i : ℕ\\) : ℕ :=\\n  \\("+name+"Data >>> \\((\\d+)\\*i\\)\\) &&& (\\d+)"));
    if(!m||mask(Number(m[1]))!==BigInt(m[2]))throw Error("unknown field width "+name);
    const width=Number(m[1]),limit=BigInt(m[2]);
    return i=>(data>>BigInt(i*width))&limit;
  }

  const lengths=lookup("blockLength"), offsets=lookup("blockStart");
  const allBits=literal("blockData"), basis=lookup("base");
  const populations=lookup("groupPresence"), firstRow=lookup("firstGuardRow");
  const neighbors=lookup("guardPresence"), firstGuard=lookup("firstGuard"), instruction=lookup("guardWord");
  function below(word, bit) {
    let count=0;
    for(let v=word&mask(bit);v;v&=v-1n)count++;
    return count;
  }
  function guard(i,j) {
    const word=populations(i>>5),bit=i%32;
    if(!((word>>BigInt(bit))&1n))return 0;
    const row=Number(firstRow(i>>5))+below(word,bit),walls=neighbors(row);
    if(!((walls>>BigInt(j))&1n))return 0;
    return Number(instruction(Number(firstGuard(row))+below(walls,j)));
  }
  const program=section.match(/private def growthWord \(i : ℕ\) : ℕ :=\n([\s\S]*?)\n\n/)[1];
  const declared=Number(program.match(/if i = 0 ∨ (\d+) ≤ i then 7/)[1]);
  const childrenWidth=Number(section.match(/\(unpackChildren k \(bits >>> (\d+)\) <<< 20\)/)[1]);
  const groups=program.split("\n").filter(line=>line.includes("growthGroup")).map(line=>{
    const found=line.match(/growthGroup(\d+) \(i-(\d+)\)/);
    const end=line.match(/\* 8 \+ ([0-6])$/),arity=line.match(/unpackChildren (\d+) \(z >>> 27\)/);
    if(!found||!end)throw Error("unknown growth dispatch");
    return {get:lookup("growthGroup"+found[1]),start:Number(found[2]),tag:BigInt(end[1]),arity:arity?Number(arity[1]):0};
  });
  if(groups[0].start!==1||groups.some((g,i)=>i&&g.start<=groups[i-1].start))throw Error("unordered growth groups");
  const bank=[7n];
  for(let g=0;g<groups.length;g++) {
    const {get,start,tag,arity}=groups[g],next=groups[g+1]?.start??declared;
    for(let i=start;i<next;i++){
      let v=get(i-start);
      if(arity){
        let data=v>>27n,expanded=0n;
        for(let j=0;j<arity;j++){expanded|=(data&mask(childrenWidth))<<BigInt(20*j);data>>=BigInt(childrenWidth);}
        if(data)throw Error("trailing growth children");
        v=(v&mask(27))|(expanded<<27n);
      }
      bank.push((v<<3n)|tag);
    }
  }
  if(bank.length!==declared)throw Error("incomplete instruction bank");
  const rawKeys=new Map();
  const key=(n,bits,pivot,seen)=>[n,bits.toString(16),pivot,seen.join(",")].join("|");
  original.rows.forEach(([n,edges,pivot,seen],i)=>{
    let bits=0n;for(const [v,u] of edges)bits|=1n<<BigInt(v*(v-1)/2+u);
    const k=key(n,bits,pivot,[...seen].sort((a,b)=>a-b));
    if(!rawKeys.has(k))rawKeys.set(k,[]);
    rawKeys.get(k).push(i);
  });
  const banks=[], bases=[], rows=[], provenance=[];
  for(let at=0;at<total;at+=16) {
    const part=at>>4,sizing=lengths(part),width=Number(sizing&15n);
    const lo=offsets(part),hi=offsets(part+1);
    let widths=sizing>>4n,bits=(allBits>>lo)&mask(Number(hi-lo)),consumed=0;
    for(let j=0;j<16&&at+j<total;j++) {
      const i=at+j,size=Number(widths&mask(width));widths>>=BigInt(width);
      const decoded=readPhysical([bits&mask(size),size],basis(i>>5));bits>>=BigInt(size);consumed+=size;
      const found=rawKeys.get(key(decoded.n,decoded.graph,decoded.pivot,decoded.seen))??[];
      if(found.length!==1||i&&found[0]<=provenance[i-1])throw Error("projected state is not a unique original predecessor "+i);
      const old=found[0];provenance.push(old);
      const [n,edges,pivot,seen]=original.rows[old];
      rows.push([n,edges,pivot,seen,[]]);
      if(i%32===0){banks.push([]);bases.push(basis(i>>5));}
      banks.at(-1).push(expandedEncoding(decoded));
    }
    if(consumed<Number(hi-lo)||widths||bits)throw Error("packed row trailing width");
  }
  if(provenance[root]!==original.root)throw Error("geodesic root changed");
  const probe="namespace Erdos64BoundedCycles.LocalDistance"+distance+"\n"+
    "private def bases : Array ℕ := #["+bases.map(b=>"0x"+b.toString(16)).join(",")+"]\n"+
    "local_search_conclude (total := "+total+") (root := "+root+")\n"+
    "near db witness ["+Array.from({length:distance+1},(_,i)=>i).join(",")+"]\n";
  const fuel=Number(section.match(/growthGuard programs growthWord (\d+) 21/)[1]),nodes=Array(7).fill(0);
  const census=auditLean(probe,{banks,ambientCap:21,rankless:true,automatic:distance===4,sharedLayers:true,
    checkDeletionHint(i,j,host){
      const entry=guard(i,j);
      return entry?validateGrowth(bank,host,entry,fuel,nodes,21):null;
    },
    onReference(i,child){rows[i][4].push(child);}
  });
  if(census.rows!==total||census.root!==root)throw Error("finite scope differs");
  return {data:{distance,bound:21,exact_two:true,near_cubic:true,root,rows},census,nodes,provenance};
}

const [worker,destination] = process.argv.slice(2);
if (!worker || !destination) throw Error("expected worker checkout and output directory");
const read = path => readFileSync(join(worker,path));
const digest = bytes => createHash("sha256").update(bytes).digest("hex");
const manifest = JSON.parse(read("checker/self-contained-packet.json"));
const pins = JSON.parse(read("checker/first-nontrivial-forks.json"));
const expected = JSON.parse(read("checker/growth-geometric-evidence.json"));
mkdirSync(destination,{recursive:true});
const records = [];
for (const pin of pins) {
  const d = pin.distance;
  const item = manifest.files[Math.min(d,6)];
  const source = read(item.source);
  if(source.length!==item.bytes || digest(source)!==item.sha256) throw Error("incorrect registered source");
  const compressed = read("search/certificates/near-distance"+d+".json.gz");
  const sha = createHash("sha1").update("blob "+compressed.length+"\0").update(compressed).digest("hex");
  if(sha!==pin.source_git_blob) throw Error("original certificate differs");
  const input = JSON.parse(gunzipSync(compressed));
  const {data,census,nodes,provenance} = growthGeometry(source.toString("utf8"),input,d);
  const baseline = expected.find(x=>x.distance===d);
  const mappingDigest = digest(provenance.join("\n")+"\n");
  if (baseline.rows!==data.rows.length || baseline.extensions!==census.branch_witnesses ||
      baseline.physical_to_original_sha256!==mappingDigest ||
      JSON.stringify(baseline.growth_nodes)!==JSON.stringify(nodes))
    throw Error("independent growth census mismatch at distance "+d);
  writeFileSync(join(destination,"distance-"+d+".json"),JSON.stringify(data)+"\n");
  records.push({distance:d,rows:data.rows.length,extensions:census.branch_witnesses,
    growth_nodes:nodes,original_blob:sha,source_sha256:digest(source),mapping_sha256:mappingDigest});
}
writeFileSync(join(destination,"census.json"),JSON.stringify(records,null,2)+"\n");
console.log(JSON.stringify(records));
