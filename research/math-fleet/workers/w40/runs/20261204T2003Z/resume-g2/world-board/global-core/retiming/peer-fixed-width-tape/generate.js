// Exact W40 rank-tape decoding experiment, source pinned to Git blob 12a71c5da27ded12c1c59060b3deb5c7e8b91fae.
// node generate.js /path/to/peer-prefix-tape/Rice.lean /output/directory
// Reproducible numeric result from the original 220 stages:
/*
{
  "input_stages": 220,
  "input_visits": 52664,
  "distinct_ranks": 8779,
  "baseline": {
    "shifts": 105328,
    "limb_proxy": 1556132,
    "visits": 52664
  },
  "records": [
    {
      "name": "Fixed8x30",
      "k": 8,
      "block": 30,
      "escapes": 5563,
      "bits": 499194,
      "hexchars": 123807,
      "blocks": 1756,
      "peak": 576,
      "shifts": 58227,
      "rankComparisons": 52664,
      "stageComparisons": 220,
      "limb_proxy": 158226,
      "tape_bytes": 139987,
      "estimated_specialized_candidate_bytes": 425052
    },
    {
      "name": "Fixed8x60",
      "k": 8,
      "block": 60,
      "escapes": 4786,
      "bits": 488316,
      "hexchars": 121568,
      "blocks": 878,
      "peak": 842,
      "shifts": 57450,
      "rankComparisons": 52664,
      "stageComparisons": 220,
      "limb_proxy": 277580,
      "tape_bytes": 130724,
      "estimated_specialized_candidate_bytes": 415789
    },
    {
      "name": "Fixed8x120",
      "k": 8,
      "block": 120,
      "escapes": 4391,
      "bits": 482786,
      "hexchars": 120424,
      "blocks": 439,
      "peak": 1644,
      "shifts": 57055,
      "rankComparisons": 52664,
      "stageComparisons": 220,
      "limb_proxy": 517498,
      "tape_bytes": 126507,
      "estimated_specialized_candidate_bytes": 411572
    },
    {
      "name": "Fixed8x240",
      "k": 8,
      "block": 240,
      "escapes": 4192,
      "bits": 480000,
      "hexchars": 119870,
      "blocks": 220,
      "peak": 2312,
      "shifts": 56856,
      "rankComparisons": 52664,
      "stageComparisons": 220,
      "limb_proxy": 996299,
      "tape_bytes": 123982,
      "estimated_specialized_candidate_bytes": 409047
    },
    {
      "name": "Fixed9x30",
      "k": 9,
      "block": 30,
      "escapes": 2912,
      "bits": 514744,
      "hexchars": 127274,
      "blocks": 1756,
      "peak": 480,
      "shifts": 55576,
      "rankComparisons": 52664,
      "stageComparisons": 220,
      "limb_proxy": 154203,
      "tape_bytes": 143454,
      "estimated_specialized_candidate_bytes": 428519
    },
    {
      "name": "Fixed9x60",
      "k": 9,
      "block": 60,
      "escapes": 2124,
      "bits": 503712,
      "hexchars": 125193,
      "blocks": 878,
      "peak": 746,
      "shifts": 54788,
      "rankComparisons": 52664,
      "stageComparisons": 220,
      "limb_proxy": 271249,
      "tape_bytes": 134349,
      "estimated_specialized_candidate_bytes": 419414
    },
    {
      "name": "Fixed9x120",
      "k": 9,
      "block": 120,
      "escapes": 1724,
      "bits": 498112,
      "hexchars": 124145,
      "blocks": 439,
      "peak": 1482,
      "shifts": 54388,
      "rankComparisons": 52664,
      "stageComparisons": 220,
      "limb_proxy": 507143,
      "tape_bytes": 130228,
      "estimated_specialized_candidate_bytes": 415293
    },
    {
      "name": "Fixed9x240",
      "k": 9,
      "block": 240,
      "escapes": 1525,
      "bits": 495326,
      "hexchars": 123640,
      "blocks": 220,
      "peak": 2342,
      "shifts": 54189,
      "rankComparisons": 52664,
      "stageComparisons": 220,
      "limb_proxy": 978671,
      "tape_bytes": 127752,
      "estimated_specialized_candidate_bytes": 412817
    },
    {
      "name": "Fixed14x30",
      "k": 14,
      "block": 30,
      "escapes": 0,
      "bits": 737296,
      "hexchars": 184109,
      "blocks": 1756,
      "peak": 420,
      "shifts": 52664,
      "rankComparisons": 52664,
      "stageComparisons": 220,
      "limb_proxy": 204280,
      "tape_bytes": 200111,
      "estimated_specialized_candidate_bytes": 485176
    },
    {
      "name": "Fixed14x60",
      "k": 14,
      "block": 60,
      "escapes": 0,
      "bits": 737296,
      "hexchars": 184222,
      "blocks": 878,
      "peak": 840,
      "shifts": 52664,
      "rankComparisons": 52664,
      "stageComparisons": 220,
      "limb_proxy": 376309,
      "tape_bytes": 193200,
      "estimated_specialized_candidate_bytes": 478265
    },
    {
      "name": "Fixed14x120",
      "k": 14,
      "block": 120,
      "escapes": 0,
      "bits": 737296,
      "hexchars": 184275,
      "blocks": 439,
      "peak": 1680,
      "shifts": 52664,
      "rankComparisons": 52664,
      "stageComparisons": 220,
      "limb_proxy": 721634,
      "tape_bytes": 190180,
      "estimated_specialized_candidate_bytes": 475245
    },
    {
      "name": "Fixed14x240",
      "k": 14,
      "block": 240,
      "escapes": 0,
      "bits": 737296,
      "hexchars": 184298,
      "blocks": 220,
      "peak": 3360,
      "shifts": 52664,
      "rankComparisons": 52664,
      "stageComparisons": 220,
      "limb_proxy": 1411372,
      "tape_bytes": 188232,
      "estimated_specialized_candidate_bytes": 473297
    }
  ],
  "scope": "All stage lists exactly preserved. Limb proxy counts 64-bit limbs of remaining words before each right shift; it is not a measured Lean runtime. Candidate byte estimates are approximate until exact assembly. No new Lean or official verdict."
}
*/
function generate(source){
 const codes=[[3,1,0],[3,5,1],[3,3,2],[3,7,3],[3,2,4],[3,6,5],[3,4,6],[4,0,7],[5,8,15],[6,9,31],[7,14,63],[8,10,127],[9,12,255],[10,11,511],[10,13,1023]];
 const assert=(v,m)=>{if(!v)throw Error(m)};
 const mask=b=>(1n<<BigInt(b))-1n;
 const limb=w=>w===0n?0:Math.ceil(w.toString(2).length/64);
 const baseline={shifts:0,limb_proxy:0,visits:0};
 const stages=[...source.matchAll(/\((\d+),(0x[0-9a-f]+)\)/g)].map(m=>{
  let w=BigInt(m[2]),base=0;const ranks=[];
  for(let i=0;i<+m[1];i++){
   const [l,b]=codes.find(([l,b,c])=>Number(w&mask(l))===c);
   baseline.limb_proxy+=limb(w);w>>=BigInt(l);
   const a=Number(w&mask(b));baseline.limb_proxy+=limb(w);w>>=BigInt(b);baseline.shifts+=2;baseline.visits++;
   const v=b===14?a:base+2**b-1+a;assert(v>=0&&v<8779,"rank bound");ranks.push(v);base=v+1;
  }assert(w===0n,"source tail");return ranks;
 });
 assert(stages.length===220&&stages.flat().length===52664&&new Set(stages.flat()).size===8779,"wrong corpus");
 const variants={},records=[];
 for(const k of [8,9,14])for(const block of [30,60,120,240]){
  const words=[];let escapes=0,bits=0,hexchars=0,blocks=0,peak=0,shifts=0,rankComparisons=0,wordCost=0;
  for(const stage of stages){
   const row=[],decoded=[];
   for(let i=0;i<stage.length;i+=block){
    const vs=stage.slice(i,i+block);let base=0,pos=0,w=0n;
    function write(x,b){assert(x>=0&&x<2**b,"field bound");w|=BigInt(x)<<BigInt(pos);pos+=b}
    for(const v of vs){const d=v-base;if(k===14)write(v,14);else if(d>=0&&d<2**k-1)write(d,k);else{write(2**k-1,k);write(v,14);escapes++}base=v+1}
    // Separate inverse, with fixed-width arithmetic rather than the source prefix decoder.
    let q=w;base=0;
    function read(b){wordCost+=limb(q);const a=Number(q%2n**BigInt(b));q/=2n**BigInt(b);shifts++;return a}
    for(let j=0;j<vs.length;j++){
     const d=read(k);const v=k===14?d:d===2**k-1?read(14):base+d;
     assert(v===vs[j],"rank inverse");decoded.push(v);rankComparisons++;base=v+1;
    }
    assert(q===0n,"encoded tail");row.push([vs.length,w]);bits+=pos;hexchars+=w.toString(16).length;peak=Math.max(peak,pos);blocks++;
   }
   assert(decoded.length===stage.length&&decoded.every((v,j)=>v===stage[j]),"stage inverse");words.push(row);
  }
  const name=`Fixed${k}x${block}`;
  const lines=[`import Common`,`namespace W40RiceTape`,``];
  if(k===14)lines.push(`def decode : Nat → Nat → List Nat`,`  | 0,_ => []`,`  | n+1,w => (w % 16384) :: decode n (w >>> 14)`);
  else lines.push(`def decode : Nat → Nat → Nat → List Nat`,`  | 0,_,_ => []`,`  | n+1,base,w =>`,`    let d := w % ${2**k}`,`    let tail := w >>> ${k}`,`    if d == ${2**k-1} then`,`      let v := tail % 16384`,`      v :: decode n (v+1) (tail >>> 14)`,`    else`,`      let v := base+d`,`      v :: decode n (v+1) tail`);
  for(let i=0;i<words.length;i+=16)lines.push(`private def chunk${i/16} : Array (Array (Nat × Nat)) := #[${words.slice(i,i+16).map(row=>`#[${row.map(([n,w])=>`(${n},0x${w.toString(16)})`).join(",")}]`).join(",")}]`);
  lines.push(`def pages : Array (Array (Array (Nat × Nat))) := #[${Array.from({length:Math.ceil(words.length/16)},(_,i)=>"chunk"+i).join(",")}]`,`def piece (i : Nat) : List Nat :=`,`  let chunks := (((pages[i/16]?).getD #[])[i%16]?).getD #[]`,`  chunks.toList.flatMap fun (n,w) => decode n ${k===14?"w":"0 w"}`,`def span (start count : Nat) := (List.range count).flatMap fun t => piece (start+t)`,`end W40RiceTape`,``);
  const lean=lines.join("\n");
  const bytes=[...lean].reduce((n,c)=>n+(c.codePointAt(0)<128?1:c.codePointAt(0)<2048?2:3),0);
  records.push({name,k,block,escapes,bits,hexchars,blocks,peak,shifts,rankComparisons,stageComparisons:words.length,limb_proxy:wordCost,tape_bytes:bytes,estimated_specialized_candidate_bytes:390009-104944+bytes});
  variants[name+".lean"]=lean;
 }
 const report={input_stages:stages.length,input_visits:stages.flat().length,distinct_ranks:new Set(stages.flat()).size,baseline,records,scope:"All stage lists exactly preserved. Limb proxy counts 64-bit limbs of remaining words before each right shift; it is not a measured Lean runtime. Candidate byte estimates are approximate until exact assembly. No new Lean or official verdict."};
 return {variants,report};
}
const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
const raw=fs.readFileSync(process.argv[2]);
const git=crypto.createHash("sha1").update("blob "+raw.length+"\0").update(raw).digest("hex");
if(git!=="12a71c5da27ded12c1c59060b3deb5c7e8b91fae")throw Error("source blob mismatch");
const {variants,report}=generate(raw.toString("utf8"));fs.mkdirSync(process.argv[3],{recursive:true});
for(const [name,content] of Object.entries(variants))fs.writeFileSync(path.join(process.argv[3],name),content);
fs.writeFileSync(path.join(process.argv[3],"report.json"),JSON.stringify(report,null,2)+"\n");
