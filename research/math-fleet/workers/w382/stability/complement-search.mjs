// Exact independent-set search on the complement of the fixed 40-point example.
import {readFileSync,writeFileSync} from "node:fs";
import {createHash} from "node:crypto";
const evidence=JSON.parse(readFileSync(new URL("./complement-33.json",import.meta.url)));
const witness=evidence.witness,external=evidence.outside;
function physicalGeometry(witness,external) {
  const W=new Map(witness.map((x,i)=>[x,i])), O=new Map(external.map((x,i)=>[x,i]));
  const groups=new Map(), all=[];
  for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++) {
    const w=[],o=[];let wm=0n,om=0;
    for(let j=0;j<4;j++){
      const x=a+j*d;
      if(W.has(x)){w.push(W.get(x));wm|=1n<<BigInt(W.get(x));}
      else {o.push(O.get(x));om+=2**O.get(x);}
    }
    if(!o.length)throw Error("invalid witness");
    const entry={id:all.length,a,d,w,o,wm,om};all.push(entry);
    if(!groups.has(om))groups.set(om,[]);
    groups.get(om).push(entry);
  }
  return {groups,all};
}
function coverDecision(edges,limit,save=false,budget=2000000){
  const bits=Array.from({length:50},(_,i)=>1n<<BigInt(i));
  const initial=edges.map(e=>({id:e.id,sites:e.sites,mask:e.sites.reduce((m,i)=>m|bits[i],0n)}));
  let nodes=0,leaves=0,maxDepth=0,packed=0,empty=0;
  function walk(rows,left,depth){
    if(++nodes>budget)throw Error("node budget "+nodes);maxDepth=Math.max(maxDepth,depth);
    if(rows.length===0)return {deletions:[]};
    if(rows[0].sites.length===0){leaves++;empty++;return save?[0,rows[0].id]:false;}
    const frequency=new Uint16Array(50),weights=new Float64Array(50);
    for(const r of rows)for(const x of r.sites){frequency[x]++;weights[x]+=1/(r.sites.length*r.sites.length);}
    const ranked=rows.map(r=>[r,r.sites.reduce((s,x)=>s+frequency[x],0)]);
    ranked.sort((a,b)=>a[0].sites.length-b[0].sites.length||a[1]-b[1]||a[0].id-b[0].id);
    let used=0n,pack=[];
    for(const [r] of ranked)if((used&r.mask)===0n){
      pack.push(r.id);used|=r.mask;
      if(pack.length>left){leaves++;packed++;return save?[1,...pack]:false;}
    }
    let chosen=ranked[0][0].sites[0],best=-1;
    const choices=ranked[0][0].sites.length===1?ranked[0][0].sites:
      Array.from({length:50},(_,i)=>i);
    for(const x of choices)if(weights[x]>best){best=weights[x];chosen=x;}
    const b=bits[chosen];
    const deleted=walk(rows.filter(r=>(r.mask&b)===0n),left-1,depth+1);
    if(deleted?.deletions)return {deletions:[chosen,...deleted.deletions]};
    const reduced=rows.map(r=>(r.mask&b)===0n?r:{id:r.id,mask:r.mask^b,sites:r.sites.filter(x=>x!==chosen)});
    reduced.sort((a,b)=>a.sites.length-b.sites.length);
    const present=walk(reduced,left,depth+1);
    if(present?.deletions)return present;
    return save?[2,chosen,deleted,present]:false;
  }
  const result=walk(initial,limit,0);
  if(result?.deletions){
    const set=new Set(result.deletions);
    if(set.size>limit||edges.some(e=>!e.sites.some(i=>set.has(i))))throw Error("bad hitting witness");
  }
  return {result,stats:{nodes,leaves,maxDepth,packed,empty}};
}
function enumerateOutside(edges,missingLimit,saveWords=true,shardBits=0,part=0){
  const bits=Array.from({length:50},(_,i)=>1n<<BigInt(i)),all=(1n<<50n)-1n;
  const initial=edges.map(e=>({id:e.id,sites:e.sites,mask:e.sites.reduce((m,i)=>m|bits[i],0n)}));
  let nodes=0,leaves=0,solutions=0;const out=[];
  function walk(rows,left,gone,keep){
    nodes++;
    if(!rows.length){
      const available=[];for(let i=0;i<50;i++)if(((gone|keep)&bits[i])===0n)available.push(i);
      function fill(from,extra,m){
        if(extra===0){solutions++;if(saveWords)out.push(Number(all^m));return;}
        for(let z=from;z<=available.length-extra;z++)fill(z+1,extra-1,m|bits[available[z]]);
      }
      fill(0,left,gone);return;
    }
    if(rows[0].sites.length===0){leaves++;return;}
    const frequency=new Uint16Array(50),weights=new Float64Array(50);
    for(const r of rows)for(const x of r.sites){frequency[x]++;weights[x]+=1/(r.sites.length*r.sites.length);}
    const ranked=rows.map(r=>[r,r.sites.reduce((s,x)=>s+frequency[x],0)]);
    ranked.sort((a,b)=>a[0].sites.length-b[0].sites.length||a[1]-b[1]||a[0].id-b[0].id);
    let used=0n,pack=0;
    for(const [r] of ranked)if(!(used&r.mask)){used|=r.mask;if(++pack>left){leaves++;return;}}
    let chosen=ranked[0][0].sites[0],best=-1;
    const choices=ranked[0][0].sites.length===1?ranked[0][0].sites:Array.from({length:50},(_,i)=>i);
    for(const x of choices)if(weights[x]>best){best=weights[x];chosen=x;}
    const b=bits[chosen];
    walk(rows.filter(r=>!(r.mask&b)),left-1,gone|b,keep);
    const reduced=rows.map(r=>!(r.mask&b)?r:{id:r.id,mask:r.mask^b,sites:r.sites.filter(x=>x!==chosen)});
    reduced.sort((a,b)=>a.sites.length-b.sites.length);
    walk(reduced,left,gone,keep|b);
  }
  if(!Number.isInteger(shardBits)||shardBits<0||shardBits>20||!Number.isInteger(part)||part<0||part>=2**shardBits)throw Error("invalid high-bit shard");
  const shift=50-shardBits,keep=BigInt(part)<<BigInt(shift),assigned=((1n<<BigInt(shardBits))-1n)<<BigInt(shift),gone=assigned^keep;
  let absent=0;for(const b of bits)if(gone&b)absent++;
  const reduced=initial.filter(r=>!(r.mask&gone)).map(r=>({id:r.id,sites:r.sites.filter(i=>!(bits[i]&keep)),mask:r.mask&~keep}));
  reduced.sort((a,b)=>a.sites.length-b.sites.length);
  if(absent<=missingLimit)walk(reduced,missingLimit-absent,gone,keep);
  if(saveWords){out.sort((a,b)=>a-b);if(out.some((x,i)=>i&&x===out[i-1]))throw Error("duplicate mask");}
  return {nodes,leaves,solutions,out};
}
function replayOutside(tree,edges,budget){
  const map=new Map(edges.map(e=>[e.id,e.sites]));let count=0;
  function walk(t,gone,kept,left){
    count++;
    function row(id){
      const e=map.get(id);if(!e||e.some(i=>gone.has(i)))throw Error("wrong edge");
      return e.filter(i=>!kept.has(i));
    }
    if(t[0]===0){if(t.length!==2||row(t[1]).length!==0)throw Error("wrong conflict");return;}
    if(t[0]===1){
      if(t.length!==left+2)throw Error("wrong packing length");
      const seen=new Set();
      for(const id of t.slice(1)){const r=row(id);if(!r.length)throw Error("empty packing component");for(const i of r){if(seen.has(i))throw Error("overlapping components");seen.add(i);}}
      return;
    }
    if(t[0]!==2||t.length!==4||left<1)throw Error("wrong split");
    const j=t[1];if(kept.has(j)||gone.has(j)||j<0||j>=50)throw Error("inconsistent split");
    walk(t[2],new Set([...gone,j]),kept,left-1);walk(t[3],gone,new Set([...kept,j]),left);
  }
  walk(tree,new Set(),new Set(),budget);return count;
}
function fastWitnessGeometry(geo) {
  const one=[],many=[];
  for(const row of geo.all){
    if(!row.w.length)continue;
    const low=row.om>>>0, high=Math.floor(row.om/4294967296);
    let wl=0, wh=0;
    for(const i of row.w){if(i<32)wl|=1<<i;else wh|=1<<(i-32);}
    const item={low,high,wl,wh,sites:row.w};
    (row.w.length===1?one:many).push(item);
  }
  return {one,many};
}
function fastCompletion(word,g){
  const low=word>>>0,high=Math.floor(word/4294967296);
  let deadLow=0,deadHigh=0;
  for(const r of g.one)if(!(r.low&~low)&&!(r.high&~high)){deadLow|=r.wl;deadHigh|=r.wh;}
  const free=[],deg=new Uint8Array(40),by=Array.from({length:40},()=>[]);
  for(let i=0;i<40;i++)if(i<32?!(deadLow&(1<<i)):!(deadHigh&(1<<(i-32))))free.push(i);
  for(const r of g.many)if(!(r.low&~low)&&!(r.high&~high)&&!(r.wl&deadLow)&&!(r.wh&deadHigh)){
    for(const i of r.sites){deg[i]++;by[i].push(r);}
  }
  free.sort((a,b)=>deg[b]-deg[a]||a-b);
  let bestLo=0,bestHi=0,largest=-1,nodes=0;
  function solve(j,a,b,total) {
    nodes++;
    if(total+free.length-j<=largest)return;
    if(j===free.length){largest=total;bestLo=a;bestHi=b;return;}
    const i=free[j];const x=i<32?a|(1<<i):a,y=i<32?b:b|(1<<(i-32));
    if(!by[i].some(r=>!(r.wl&~x)&&!(r.wh&~y)))solve(j+1,x,y,total+1);
    solve(j+1,a,b,total);
  }
  solve(0,0,0,0);
  const best=free.filter(i=>i<32?(bestLo&(1<<i)):(bestHi&(1<<(i-32)))).sort((a,b)=>a-b);
  return {largest,best,nodes,unforced:free.length};
}
const size=Number(process.argv[2]),output=process.argv[3],shardBits=Number(process.argv[4]??0),part=Number(process.argv[5]??0);
if(!Number.isInteger(size)||size<1||size>33||!output)throw Error("usage: node complement-search.mjs POPULATION OUTPUT.json [HIGH_BITS PART]");
const physical=physicalGeometry(witness,external),shape=fastWitnessGeometry(physical);
const edges=physical.all.filter(r=>!r.w.length).map(r=>({id:r.id,sites:r.o}));
if(edges.length!==161||replayOutside(evidence.tree,edges,16)!==2941)throw Error("complement rank certificate");
const classified=enumerateOutside(edges,50-size,true,shardBits,part),hist={},attain=[];
let top=-1,steps=0;
const hash=createHash("sha256");
for(const m of classified.out){
  if(Math.floor(m/2**(50-shardBits))!==part)throw Error("mask escaped its shard");
  hash.update(String(m)+"\n");
  const result=fastCompletion(m,shape);
  hist[result.largest]=(hist[result.largest]||0)+1;
  steps+=result.nodes;
  if(result.largest>top){top=result.largest;attain.length=0;}
  if(result.largest===top)attain.push([m,result.best]);
}
for(const [m,spots] of attain){
  const selected=new Set([...spots.map(i=>witness[i]),...external.filter((_,i)=>Math.floor(m/2**i)%2)]);
  if(selected.size!==size+top||physical.all.some(({a,d})=>[0,1,2,3].every(j=>selected.has(a+j*d))))throw Error("inadmissible maximizer");
}
const result={outside:size,masks:classified.solutions,classification_nodes:classified.nodes,
  decimal_catalogue_sha256:hash.digest("hex"),maximum_inside_witness:top,maximum_total:size+top,
  extension_histogram:hist,extension_nodes:steps,attaining_extensions:attain};
if(shardBits){result.shard_bits=shardBits;result.part=part;}
if(!classified.solutions){result.maximum_inside_witness=null;result.maximum_total=null;}
writeFileSync(output,JSON.stringify(result,null,2)+"\n");
console.log(JSON.stringify({outside:size,masks:classified.solutions,maximum_total:size+top}));
