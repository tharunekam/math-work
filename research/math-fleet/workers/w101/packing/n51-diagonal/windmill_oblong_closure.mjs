// Run: node windmill_oblong_closure.mjs > survey.json
import { readFileSync } from "node:fs";
import { gunzipSync } from "node:zlib";
import { createHash } from "node:crypto";
const data = (name) => readFileSync(new URL(name, import.meta.url),"utf8");
function windmillBoards(source, limit) {
  const gcd=(a,b)=>b?gcd(b,a%b):a, witnesses=new Map(),families=new Set();
  for(const board of source.boards) {
    const g=board.tiles.reduce((v,t)=>gcd(v,t[0]),0), key=board.tiles.map(t=>t[0]/g).sort((a,b)=>a-b).join(",");
    if(families.has(key))continue;
    families.add(key);
    const originals=board.tiles.map(t=>t.map(x=>x/g));
    if(!originals.every(t=>t.every(Number.isInteger)) || board.side%g)throw Error("incomplete primitive normalization");
    const mx=Math.max(...originals.map(t=>t[0]));
    for(let q=1;q*mx<=limit;q++) {
      let m=0n,valid=true,tiles=[];
      for(const [k,x,y,w,h] of originals) {
        const v=q*k;
        if(v===1){valid=false;break;}
        const pair=3n<<BigInt(v-2);
        if(m&pair){valid=false;break;}
        m|=pair;
        if(w<h)tiles.push([v-1,q*x,q*y,v,v-1],[v,q*x,q*y+v-1,v,v+1]);
        else tiles.push([v-1,q*x,q*y,v-1,v],[v,q*x+v-1,q*y,v+1,v]);
      }
      if(!valid)continue;
      const side=q*board.side/g;
      let area=0,seen=0n;
      for(let i=0;i<tiles.length;i++){
        const [k,x,y,w,h]=tiles[i],b=1n<<BigInt(k-1);
        if(seen&b || Math.min(w,h)!==k || Math.max(w,h)!==k+1 || x<0 || y<0 || x+w>side || y+h>side)throw Error("invalid oblong");
        seen|=b;area+=w*h;
        for(let j=0;j<i;j++){const [,xx,yy,ww,hh]=tiles[j];if(x<xx+ww&&xx<x+w&&y<yy+hh&&yy<y+h)throw Error("overlap");}
      }
      if(seen!==m || area!==side*side)throw Error("coverage");
      witnesses.set(m,{side,tiles,source:board.mask,g,q});
    }
  }
  return {families:families.size,witnesses};
}
function macroClosure(seeds,spec) {
  const have=new Set(seeds),parents=new Map();
  for(const m of have)for(const [k,recipes] of spec){
    const bit=1n<<BigInt(k-1);
    if(!(m&bit))continue;
    const rest=m^bit;
    for(const child of recipes){if(rest&child)continue;const v=rest|child;if(have.has(v))continue;have.add(v);parents.set(v,[m,k,child]);}
  }
  return {have,parents};
}
function prepare(base, extraHex, catalogs, domino, bound) {
  const spec=new Map();
  for(const cat of catalogs)for(const item of cat.catalogue){
    for(const [ms,tiles] of item.recipes){
      const k=item.k; let mask=0n, sum=0;
      for(let i=0;i<tiles.length;i++) {
        const [v,x,y,w,h]=tiles[i];const b=1n<<BigInt(v-1);
        if(mask&b||Math.min(w,h)!==v||Math.max(w,h)!==v+1||x<0||y<0||x+w>k||y+h>k+1)throw Error("donor");
        mask|=b;sum+=w*h;
        for(let j=0;j<i;j++){const [,xx,yy,ww,hh]=tiles[j];if(x<xx+ww&&xx<x+w&&y<yy+hh&&yy<y+h)throw Error("donor overlap");}
      }
      if(mask!==BigInt(ms)||sum!==k*(k+1))throw Error("donor area");
      if(!spec.has(k))spec.set(k,[]);spec.get(k).push(mask);
    }
  }
  if(!spec.has(55))spec.set(55,[]);spec.get(55).push((1n<<20n)-1n);
  const before=new Set([...base,...extraHex].map(s=>BigInt("0x"+s)));
  const old=macroClosure(before,spec);
  const fresh=windmillBoards(domino,bound);
  const generated=[...fresh.witnesses.keys()];
  const after=macroClosure([...old.have,...generated],spec);
  return {counts:[before.size,old.have.size,fresh.families,generated.length,generated.filter(x=>!old.have.has(x)).length,after.have.size],newRoots:[...after.have].filter(x=>!old.have.has(x)),witnesses:fresh.witnesses,masks:[...after.have]};
}
function exactPrefix(n, masks, cap) {
  const full=(1n<<BigInt(n))-1n, pool=masks.filter(m=>m<=full), cols=Array.from({length:n},()=>[]),bits=Array.from({length:n},(_,i)=>1n<<BigInt(i));
  for(const m of pool)for(let i=0;i<n;i++)if(m&bits[i])cols[i].push(m);
  const order=Array.from({length:n},(_,i)=>i).sort((a,b)=>cols[a].length-cols[b].length);
  let visits=0,maxDepth=0,cut=false;const trail=[];
  function dfs(rem) {
    maxDepth=Math.max(maxDepth,trail.length);if(++visits>cap){cut=true;return false;}
    if(!rem)return trail.length>=2;
    let best=null, size=1e9;
    for(const i of order){
      if(!(rem&bits[i]))continue;
      const options=[];
      for(const m of cols[i])if((m&rem)===m){options.push(m);if(options.length>=size)break;}
      if(options.length===0)return false;
      if(options.length<size){size=options.length;best=options;}
    }
    for(const m of best){trail.push(m);if(dfs(rem^m))return true;trail.pop();if(cut)return false;}
    return false;
  }
  const found=dfs(full);return {n,eligible:pool.length,visits,maxDepth,status:found?"witness":cut?"partial":"excluded",chosen:found?trail.map(x=>x.toString(16)):[]};
}
function checkNewRoots(n,pool,delta,cap) {
  const full=(1n<<BigInt(n))-1n;
  const columns=Array.from({length:n},()=>[]),bits=Array.from({length:n},(_,i)=>1n<<BigInt(i));
  let eligible=0;
  for(const m of pool){
    if(m>full)continue;eligible++;
    let v=m,pos=0;
    while(v){let lo=Number(v&0xffffffffn)>>>0;while(lo){const b=lo&-lo;columns[pos+31-Math.clz32(b)].push(m);lo=(lo^b)>>>0;}v>>=32n;pos+=32;}
  }
  const order=Array.from({length:n},(_,i)=>i).sort((i,j)=>columns[i].length-columns[j].length);
  const unique=delta.filter(m=>m<=full);
  let visits=0,cut=false,maxDepth=0,alreadyImpossible=false;
  const used=[];
  function walk(rest,time){
    visits++;maxDepth=Math.max(maxDepth,used.length);if(visits>cap){cut=true;return false;}
    if(rest===0n)return used.length>=2;
    let best=null,sz=Infinity;
    for(const i of order){
      if(!(rest&bits[i]))continue;
      const options=[];
      for(const m of columns[i])if((m&rest)===m){options.push(m);if(options.length>=sz)break;}
      if(!options.length)return false;
      if(options.length<sz){sz=options.length;best=options;}
    }
    for(const m of best){used.push(m);if(walk(rest^m,time+1))return true;used.pop();if(cut)return false;}
    return false;
  }
  let found=false;
  if(order.some(i=>columns[i].length===0))alreadyImpossible=true;
  else for(const m of unique){
    used.push(m);if(walk(full^m,1)){found=true;break;}used.pop();if(cut)break;
  }
  return {n,eligible,newBoards:unique.length,visits,maxDepth,uncoveredLabel:alreadyImpossible?order.find(i=>!columns[i].length)+1:null,status:found?"witness":cut?"partial":"excluded",solution:found?used.map(m=>m.toString(16)):[]};
}
const packed=JSON.parse(data("../r121/finite-square-inventory-masks.json"));
const buf=Buffer.from(packed.gzip_base64,"base64");
if(createHash("sha256").update(buf).digest("hex")!==packed.compressed_sha256)throw Error("archive digest mismatch");
const base=[];
let mask=0n, delta=0n, shift=0n;
for(const v of gunzipSync(buf)){
  delta|=BigInt(v&127)<<shift;
  if(v&128){shift+=7n;continue;}
  mask+=delta;base.push(mask.toString(16));delta=shift=0n;
}
if(base.length!==packed.mask_count || shift!==0n)throw Error("invalid mask stream");
const oldSource=data("./expanded_macro_exact_cover.py");
const extras=JSON.parse(oldSource.match(/raw\.update\(int\(x,16\) for x in (\[.*?\])\)/)[1]).concat(["4140254082"]);
const macros=["../n51-cpsat/oblong-refinements-through29.json","../n51-cpsat/oblong-refinements-30-35.json"].map(x=>JSON.parse(data(x)));
const survey=prepare(base,extras,macros,JSON.parse(data("./domino-windmill-64.json")),256);
if(process.argv.includes("--published")) {
  const donors=JSON.parse(data("./jandhyala-oblong-donors-248.json")).raw_files;
  const catalogue=donors.map(([k,path,digest,mask,tiles])=>({k,recipes:[[BigInt("0x"+mask).toString(10),tiles]]}));
  const combined=prepare(base,extras,[...macros,{catalogue}],JSON.parse(data("./domino-windmill-64.json")),256);
  const excluded=new Set(survey.masks),fresh=combined.masks.filter(m=>!excluded.has(m));
  const previous=JSON.parse(data("./windmill-oblong-closure-256.json")).results;
  const results=[];
  for(let n=2;n<=256;n++){
    if(n%4===1)continue;
    if(!previous.some(r=>r.n===n&&r.status==="excluded"))throw Error("missing baseline exclusion");
    results.push(checkNewRoots(n,combined.masks,fresh,1000000));
  }
  console.log(JSON.stringify({masks:combined.masks.length,additional:fresh.length,results},null,2));
} else {
const previous=JSON.parse(data("./expanded-macro-exact-cover.json")).raw;
const results=[];
for(let n=2;n<=256;n++){
  // Every oblong has even area, hence each individual square has even side.
  // The sum of prefix areas n(n+1)(n+2)/3 is 2 mod 4 for n=1 mod 4.
  if(n%4===1)continue;
  if(n>=39 && n<=96 && !previous.some(r=>r.n===n && r.status==="excluded"))throw Error("missing previous exclusion");
  results.push(n<39?exactPrefix(n,survey.masks,400000):checkNewRoots(n,survey.masks,survey.newRoots,400000));
}
console.log(JSON.stringify({counts:survey.counts,results},null,2));
}
