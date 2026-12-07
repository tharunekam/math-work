import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import {verifiedBoards} from "../forbidden/independent.mjs";
const read=file=>readFileSync(new URL(file,import.meta.url),"utf8");
const sha=source=>createHash("sha256").update(source).digest("hex");
const reference=JSON.parse(read("./replay.json"));
const seed=read("../forbidden/Seed2139.lean"), barred=read("../forbidden/NegativeCheck.lean");
const n=Number(seed.match(/def root : Board := ⟨(\d+),/)[1]);
const board=BigInt(seed.match(/def root[^\n]+? (0x[0-9a-f]+)/)[1]);
const root=Array.from({length:n},(_,i)=>Number((board>>BigInt(22*i))&((1n<<BigInt(n))-1n)));
const excluded=Array.from(barred.match(/def edges[^\n]+/)[0].matchAll(/\((\d+), (\d+)\)/g),m=>[Number(m[1]),Number(m[2])]);
const pivots=BigInt(seed.match(/then (0x[0-9a-f]+) else 0/)[1]);
const longMask=BigInt(seed.match(/def includeLong[\s\S]*?\((0x[0-9a-f]+)\s*:\s*Nat\)/)[1]);

function replayWithGuides(options,root,excluded,pivots,longMask) {
 const metrics={pathVisits:0,calls:0,perNode:Array(803).fill(0)};
 const rows=[],tape=[];let cursor=0;
 function count(v){v-=v>>>1&0x55555555;v=(v&0x33333333)+(v>>>2&0x33333333);return (v+(v>>>4)&0xf0f0f0f)*0x1010101>>>24;}
 function edge(g,u,v){const b=g.slice();if(v===b.length)b.push(0);b[u]|=1<<v;b[v]|=1<<u;return b;}
 function prune(g,u,targets,past,depths,pos){
    metrics.calls++;const key=pos+"/"+(past??0),book=options.tables;
    const records=options.lookup?[3,7,15].map((width,slot)=>{
      const phase=past?32-Math.clz32(past):0;
      const code=options.lookup(pos,phase,slot),layers=Array.from({length:width},(_,i)=>Number((code>>BigInt(21*i))&0x1fffffn));
      return {targets:layers[0],layers};
    }):(book[key]??(book[key]=[null,null,null].map(()=>({targets:0,vertices:0,edges:Array(g.length).fill(0),direct:Array(g.length).fill(0),layers:Array(16).fill(0)}))));
     const walk=(v,used,left,sequence,record,mode)=>{
      metrics.pathVisits++; metrics.perNode[pos]++;
      let choices=g[v]&~used;if(v===u&&past!==null)choices&=past;
      if(mode==="vertices")choices&=record.vertices;
      if(mode==="edges")choices&=record.edges[v];if(mode==="direct"||mode==="combined")choices&=record.direct[v];if(mode==="layers"||mode==="combined")choices&=record.layers[left-1];
      if(left===1){
        let found=targets&choices;
        if(mode==="record")while(found){const bit=found&-found;found^=bit;const t=31-Math.clz32(bit);
          record.targets|=bit;record.vertices|=used|bit;
          const route=[...sequence,t];
          for(let i=1;i<route.length;i++){const a=route[i-1],b=route[i];record.edges[a]|=1<<b;record.edges[b]|=1<<a;record.direct[a]|=1<<b;record.layers[route.length-i-1]|=1<<b;}
        }
        targets&=~choices;return;
      }
      while(choices&&targets){const bit=1<<(31-Math.clz32(choices));choices^=bit;const w=31-Math.clz32(bit);walk(w,used|bit,left-1,mode==="record"?[...sequence,w]:null,record,mode);}
    };
    for(let i=0;i<depths.length;i++){
      const r=records[i], mode=options.mode;
      const retained=mode==="record"?0:targets&~r.targets;
      if(mode!=="record")targets&=r.targets;
      if(targets)walk(u,1<<u,depths[i],mode==="record"?[u]:null,r,mode);
      targets|=retained;
    }return targets;
 }

 function analyze(g,pivot,dep,pos){
   const degrees=g.map(count),high=degrees.reduce((m,d,i)=>m|(d>=4?1<<i:0),0),need=(pivot<2?2:3)-degrees[pivot];let initial=0;
   for(let t=2;t<g.length;t++)if(t!==pivot&&!(g[pivot]&(1<<t))&&!(degrees[t]>=3&&(g[t]&(3|high))))initial|=1<<t;
   const available=prune(g,pivot,initial,null,dep,pos);return {need,available,minimum:Math.max(0,need-count(available))};
 }
 function visit(g,depth){const pos=rows.length;rows.push({g,depth});if(pos>803)throw Error("tree grew");
   if(excluded.every(([i,j])=>g[i]&(1<<j))){tape.push(23);return;}
   const degrees=g.map(count),high=degrees.reduce((m,d,i)=>m|(d>=4?1<<i:0),0);
   if(g.some((row,i)=>degrees[i]>=4&&(row&high))){tape.push(22);return;}
   const eligible=degrees.map((d,i)=>d<(i<2?2:3)?i:-1).filter(v=>v>=0);
   if(!eligible.length)throw Error("unclosed");
   const n=eligible.length===1?0:32-Math.clz32(eligible.length-1);
   const rank=Number((pivots>>BigInt(cursor))&((1n<<BigInt(n))-1n));cursor+=n;
   const u=eligible[rank];if(u===undefined)throw Error("pivot out of range");tape.push(u);
   const depths=(longMask>>BigInt(pos))&1n?[3,7,15]:[3,7];const {need,available}=analyze(g,u,depths,pos);const groups=[],by=new Map();
   for(let i=2;i<g.length;i++)if(available&(1<<i)){if(!by.has(g[i])){const group=[];groups.push(group);by.set(g[i],group);}by.get(g[i]).push(i);}
   function choose(index,old,left){if(index<groups.length){for(let k=0;k<=Math.min(left,groups[index].length);k++)choose(index+1,old.concat(groups[index].slice(0,k)),left-k);return;}
     if(g.length+left>21)return;let next=g,past=0;for(const v of old){if(past&&!prune(next,u,1<<v,past,depths,pos))return;next=edge(next,u,v);past|=1<<v;}
     for(let k=0;k<left;k++)next=edge(next,u,next.length);visit(next,depth+1);}
   choose(0,[],need);
 }
 visit(root,1);return {metrics,tape,cursor,nodes:rows.length,rows};
}

function packGuides(tables,nodeCount) {
 const sizes=[3,7,15], dicts=sizes.map(()=>new Map([["0",0]])), bank=sizes.map(()=>[0n]);
 const starts=[],entries=[];
 function half(xs,v){xs.push(v&255,(v>>8)&255);}
 for(let pos=0;pos<nodeCount;pos++){
   half(starts,entries.length/7);
   const phases=Object.entries(tables).filter(([key])=>Number(key.split("/")[0])===pos)
     .map(([key,r])=>{const mask=Number(key.split("/")[1]);if(mask&&(mask&(mask-1)))throw Error("recorded more than one previously added neighbor");return [mask?32-Math.clz32(mask):0,r];}).sort((a,b)=>a[0]-b[0]);
   for(const [phase,record] of phases){
     const ids=sizes.map((width,k)=>{
       const r=record[k];if(r.targets!==r.layers[0])throw Error("endpoint mask differs from layer zero");
       let bits=0n;for(let d=width-1;d>=0;d--)bits=(bits<<21n)|BigInt(r.layers[d]);
       const key=bits.toString(16);if(!dicts[k].has(key)){dicts[k].set(key,bank[k].length);bank[k].push(bits);}return dicts[k].get(key);
     });
     if(ids.some(Boolean)){entries.push(phase);for(const id of ids)half(entries,id);}
   }
 }
 half(starts,entries.length/7);
 function words(items,field,group){const out=[];for(let i=0;i<items.length;i+=group){let n=0n;for(let j=Math.min(items.length,i+group)-1;j>=i;j--)n=(n<<BigInt(field))+BigInt(items[j]);out.push(n);}return out;}
 const tablesOut={startWord:words(starts,8,256),entryWord:words(entries,8,256),
   threeWord:words(bank[0],63,32),sevenWord:words(bank[1],147,32),fifteenWord:words(bank[2],315,32)};
 function decision(xs,lo,hi){if(hi-lo===1)return "0x"+xs[lo].toString(16);const mid=(lo+hi)>>1;return "(if index < "+mid+" then "+decision(xs,lo,mid)+" else "+decision(xs,mid,hi)+")";}
 const defs=Object.entries(tablesOut).map(([name,list])=>"private def "+name+" (index : Nat) : Nat :=\n  "+(list.length===1?"0x"+list[0].toString(16):"if index < "+list.length+" then "+decision(list,0,list.length)+" else 0")+"\n").join("\n");
 const prefix="import MaskPaths\n\n/-! Packed per-depth guidance for the complete marked diagram. -/\nnamespace W402.Seeded.LayerData\n\n"+defs;
 const decoding=`private def readByte (word : Nat → Nat) (address : Nat) : Nat :=
  (word (address / 256) >>> (8 * (address % 256))) &&& 0xff

private def readHalf (word : Nat → Nat) (address : Nat) : Nat :=
  readByte word address + 256 * readByte word (address + 1)

private def findPhase (phase : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, index =>
    let current := readByte entryWord (7 * index)
    if phase = current then index + 1
    else if phase < current then 0 else findPhase phase fuel (index + 1)

private def readCode (word : Nat → Nat) (width index : Nat) : Nat :=
  (word (index / 32) >>> (width * (index % 32))) &&& ((1 <<< width) - 1)

def plansAt (position phase slot : Nat) : Nat :=
  let start := readHalf startWord (2 * position)
  let stop := readHalf startWord (2 * (position + 1))
  match findPhase phase (stop - start) start with
  | 0 => 0
  | entry + 1 =>
    let index := readHalf entryWord (7 * entry + 1 + 2 * slot)
    if slot = 0 then readCode threeWord 63 index
    else if slot = 1 then readCode sevenWord 147 index
    else readCode fifteenWord 315 index

end W402.Seeded.LayerData
`;
 return {source:prefix+"\n"+decoding,counts:bank.map(b=>b.length),entries:entries.length/7,starts_bytes:starts.length,
   packed_population:bank.map((b,i)=>Math.ceil(b.length*sizes[i]*21/8)),tables: Object.fromEntries(Object.entries(tablesOut).map(([k,v])=>[k,v.map(n=>n.toString(16))]))};
}

function readTables(source) {
 const words={};
 for(const name of ["startWord","entryWord","threeWord","sevenWord","fifteenWord"]){
   const begin=source.indexOf("private def "+name+" (index : Nat) : Nat :=");
   if(begin<0)throw Error("missing data word "+name);
   const end=source.indexOf("\n\n",begin);
   words[name]=[...source.slice(begin,end).matchAll(/0x[0-9a-f]+/g)].map(m=>BigInt(m[0]));
   if(!words[name].length)throw Error("empty packed bank "+name);
 }
 const octet=(name,at)=>Number(((words[name][Math.floor(at/256)]??0n)>>BigInt(8*(at%256)))&255n);
 const half=(name,at)=>octet(name,at)+256*octet(name,at+1);
 return (position,phase,slot)=>{
   const start=half("startWord",2*position),stop=half("startWord",2*position+2);
   if(stop<start)throw Error("offset table descends");
   for(let entry=start;entry<stop;entry++){
     const tag=octet("entryWord",7*entry);
     if(tag>phase)return 0n;
     if(tag===phase){const index=half("entryWord",7*entry+1+2*slot);
       const size=[63,147,315][slot],name=["threeWord","sevenWord","fifteenWord"][slot];
       const part=words[name][Math.floor(index/32)]??0n;
       return (part>>BigInt(size*(index%32)))&((1n<<BigInt(size))-1n);
     }
   }
   return 0n;
 };
}
const tables={};
const run=options=>replayWithGuides(options,root,excluded,pivots,longMask);
const original=run({mode:"record",tables});
const sameBoards=replay=>JSON.stringify(replay.rows)===JSON.stringify(verifiedBoards);
if(!sameBoards(original)||original.metrics.pathVisits!==reference.original_physical_visits)throw Error("original physical search differs");
const packed=packGuides(tables,803);
const source=read("./LayerData.lean");
if(packed.source!==source||sha(source)!==reference.packed_source_sha256)throw Error("packed Lean source differs");
const lookup=readTables(source);
let tested=0;
for(let pos=0;pos<803;pos++)for(let phase=0;phase<=21;phase++)for(let slot=0;slot<3;slot++){
  const before=tables[pos+"/"+(phase?1<<(phase-1):0)]?.[slot];
  const expected=(before?.layers??[]).reduce((a,v,i)=>a|(BigInt(v)<<BigInt(21*i)),0n);
  if(lookup(pos,phase,slot)!==expected)throw Error("decoded mask differs at "+[pos,phase,slot]);
  tested++;
}
const replay=run({mode:"layers",tables:{},lookup});
if(!sameBoards(replay)||replay.nodes!==reference.nodes||replay.cursor!==reference.final_cursor||
    sha(replay.tape.join(","))!==reference.original_tape_sha256||replay.metrics.pathVisits!==reference.decoded_physical_visits||
    tested!==reference.roundtrip_lookups)throw Error("complete decoded 803-node proof trace differs");
for(const mode of ["targets","vertices","edges","direct","layers","combined"]){
  const variant=run({mode,tables});
  if(!sameBoards(variant)||variant.cursor!==replay.cursor||variant.metrics.pathVisits!==reference.comparison[mode])
    throw Error("comparison differs for "+mode);
}
const boundaries=JSON.parse(read("./interval-costs.json"));
const seedProof=read("./Seed2139.lean");
const cases=Array.from(seedProof.matchAll(/theorem visit(\d+) :\s+segmentProgram\.visit (\d+) board(\d+) ⟨(\d+), (\d+), \.empty⟩ = some ⟨(\d+), (\d+), \.empty⟩ :=( by)?/g),m=>({
  pos:+m[1],fuel:+m[2],board:+m[3],start:+m[4],head:+m[5],end:+m[6],tail:+m[7],leaf:!!m[8]
}));
for(const item of cases){
  const end=item.leaf?item.end:item.pos+1;
  item.baseline=original.metrics.perNode.slice(item.pos,end).reduce((a,b)=>a+b,0);
  item.guided=replay.metrics.perNode.slice(item.pos,end).reduce((a,b)=>a+b,0);
}
if(JSON.stringify(cases)!==JSON.stringify(boundaries.cases))throw Error("per-declaration original and guided calculation counts differ");
console.log(JSON.stringify(reference,null,2));
