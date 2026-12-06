import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {gunzipSync} from "node:zlib";
import {join} from "node:path";
import {fileURLToPath} from "node:url";

function verifyMarkedGeometry(leaf, geometry, params, digest) {
  const val = name => BigInt(leaf.match(new RegExp("^private def "+name+" : ℕ := (0x[0-9a-f]+)$","m"))[1]);
  const take=(x,start,width)=>(x>>BigInt(start))&((1n<<BigInt(width))-1n);
  const desc=val("blockSizes"), off=val("blockOffsets"), data=val("blockData");
  const center=val("baseCenters"), centerStarts=val("baseStarts"), centerDiff=val("baseChanges");
  const compiled=leaf.slice(leaf.indexOf("private def rowBlock "),leaf.indexOf("private def fields "));
  const sw=Number(compiled.match(/blockSizes >>> \((\d+)\*slot\)/)[1]),ow=Number(compiled.match(/blockOffsets >>> \((\d+)\*slot\)/)[1]);
  const cw=Number(compiled.match(/baseCenters >>> \((\d+)\*\(i\/16\)\)/)[1]),bw=Number(compiled.match(/baseStarts >>> \((\d+)\*i\)/)[1]);
  const plan=BigInt(compiled.match(/let labelWidth := \((0x[0-9a-f]+) >>>/)[1]);
  const base=new Map(), cached=new Map();let projections=0;const records=[];
  function basis(i){
    if(base.has(i))return base.get(i);
    let result=take(center,cw*Math.floor(i/16),cw);
    const first=Number(take(centerStarts,bw*i,bw)),past=Number(take(centerStarts,bw*(i+1),bw));
    for(let pos=first;pos<past;pos++)result^=1n<<take(centerDiff,8*pos,8);
    base.set(i,result);return result;
  }
  const rank=new Map();for(const [lo,hi] of params.block_intervals)for(let k=lo;k<=hi;k++)rank.set(k,rank.size);
  const selected=[...params.intervals.flatMap(([a,b])=>Array.from({length:b-a+1},(_,i)=>a+i)),...params.terminals].sort((a,b)=>a-b);
  for(const original of selected){
    const b=original>>4, slot=original&15;
    if(!cached.has(b)){
      const p=rank.get(b),lo=Number(take(off,ow*p,ow)),hi=Number(take(off,ow*(p+1),ow));
      const info=take(desc,sw*p,sw),lw=Number(info&15n),raw=take(data,lo,hi-lo),words=[];
      let here=0;
      for(let j=0;j<16;j++){const width=Number(take(info,4+lw*j,lw));words.push(take(raw,here,width));here+=width;}
      cached.set(b,words);
    }
    let v=cached.get(b)[slot];
    const read=w=>{const r=Number(take(v,0,w));v>>=BigInt(w);return r;};
    const unary=()=>{let n=0;while(!read(1))if(++n>210)throw Error("unterminated geometry");return n;};
    const n=21-unary(),g=unary(),changes=(2**g)+read(g)-1,field=Number(take(plan,3*changes,3));
    const width=n*(n-1)/2;let mask=take(basis(original>>5),0,width),next=0;
    for(let i=0;i<changes;i++){const gap=unary()*2**field+read(field);next+=gap;if(next>=width)throw Error("edge out of range");mask ^= 1n<<BigInt(next++);}
    const neighbors=Array.from({length:n},()=>[]),links=[];
    for(let i=1,pos=0;i<n;i++)for(let j=0;j<i;j++,pos++)if((mask>>BigInt(pos))&1n){neighbors[i].push(j);neighbors[j].push(i);links.push([i,j]);}
    const candidates=neighbors.flatMap((ns,i)=>ns.length<(i<2?2:3)?[i]:[]);
    const pw=candidates.length<=1?0:Math.ceil(Math.log2(candidates.length));const pivot=candidates[read(pw)],used=new Set(neighbors[pivot]);
    for(let j=0;j<(pivot<2?0:2-neighbors[pivot].length);j++){const u=read(5);if(u<n)used.add(u);else if(u!==31)throw Error("bad unused neighbor");}
    const seen=[...used].sort((a,b)=>a-b),src=geometry.rows[original];
    if(n!==src[0]||pivot!==src[2]||JSON.stringify(links)!==JSON.stringify(src[1])||JSON.stringify(seen)!==JSON.stringify(src[3]))throw Error("geometric projection differs at row "+original);
    records.push(original+" "+n+" "+mask.toString(16)+" "+pivot+" "+seen.join(","));
    projections++;
  }
  return {active:params.active,terminal_projections:params.terminals.length,all_projections:projections,
    marked_graphs_sha256:digest(records.join("\n")+"\n")};
}

const worker=fileURLToPath(new URL("../", import.meta.url)), destination=process.argv[2];
if(!destination)throw Error("expected generated repository directory");
const read=p=>readFileSync(join(worker,p));
const pins=JSON.parse(read("checker/first-nontrivial-forks.json"));
const plan=JSON.parse(read("checker/marked-packet.json")), proofs=JSON.parse(read("checker/verified-stock-packet.json"));
const expected=JSON.parse(read("checker/marked-graphs.json")), actual=[];
const hash=s=>createHash("sha256").update(s).digest("hex");
for(let distance=2;distance<=5;distance++){
 const raw=read("search/certificates/near-distance"+distance+".json.gz"), pin=pins[distance-2];
 if(createHash("sha1").update(`blob ${raw.length}\0`).update(raw).digest("hex")!==pin.source_git_blob)throw Error("graph archive differs");
 const original=JSON.parse(gunzipSync(raw)), parent=proofs.files[distance].path.replace(/\.lean$/,"");
 for(const region of plan.regions.filter(r=>r.distance===distance)){
   const path=parent+".R1.H"+region.case+".lean", bytes=readFileSync(join(destination,path));
   if(hash(bytes)!==plan.files.find(x=>x.path===path).sha256)throw Error("source differs");
   actual.push({distance,case:region.case,...verifyMarkedGeometry(bytes.toString("utf8"),original,region,hash)});
 }
}
if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error("graph audit differs");
console.log(JSON.stringify(actual,null,2));
