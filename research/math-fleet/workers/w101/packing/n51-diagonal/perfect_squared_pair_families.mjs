import fs from "node:fs";
import {fileURLToPath} from "node:url";
import path from "node:path";

export function joinedSquaredBoards(sources,windmills){
  function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return a;}
  function isPrime(n){if(n<2)return false;for(let v=2;v*v<=n;v++)if(!(n%v))return false;return true;}
  const primitive=new Map();let physicallyCompatible=0,sourcePairs=0;
  const src=[[1,[[1,0,0,1,1]]],...sources];
  for(let i=0;i<src.length;i++)for(let j=i+1;j<src.length;j++){
    sourcePairs++;
    const [a,A]=src[i],[b,B]=src[j],d=gcd(a,b),L=a/d*b,sa=b/d,sb=a/d;
    const scales=[...A.map(p=>p[0]*sa),...B.map(p=>p[0]*sb)].sort((a,b)=>a-b);
    if(new Set(scales).size!==scales.length)continue;
    physicallyCompatible++;let g=scales.reduce(gcd);const ks=scales.map(k=>k/g),side=2*L/g;
    if(!Number.isInteger(side)||ks.reduce((t,k)=>t+2*k*k,0)!==side*side)throw Error("wrong square area");
    const key=ks.join(",");if(!primitive.has(key))primitive.set(key,{ks,side,max:ks.at(-1),sources:[i-1,j-1],scales:[sa,sb],g});
  }
  const raw=[...primitive.values()],all=new Map(primitive);
  for(const b of windmills){const ks=[];const mask=BigInt(b.mask);for(let j=1;j<=64;j++)if(mask&(1n<<BigInt(j-1)))ks.push(j);
    const g=ks.reduce(gcd),kk=ks.map(k=>k/g);all.set(kk.join(","),{ks:kk,max:kk.at(-1),side:b.side/g});}
  const cheapest=new Map();for(const b of all.values())for(const k of b.ks)cheapest.set(k,Math.min(cheapest.get(k)??Infinity,b.max));
  const largestIndividualPrime=Math.max(...[...cheapest.keys()].filter(isPrime));
  const maxPrefix=Math.max(126,2*largestIndividualPrime),firstCovered=new Array(maxPrefix+1).fill(Infinity);
  for(const [k,size] of cheapest)for(let t=1;t*k<=maxPrefix;t++)firstCovered[t*k]=Math.min(firstCovered[t*k],t*size);
  const pure=[],beyondRaw=[],witnesses=[];
  for(let m=1;m<=maxPrefix;m++){
    let bad=0,badAfter63=0;for(let k=1;k<=m;k++)if(firstCovered[k]>m){if(!bad)bad=k;if(k>63&&!badAfter63)badAfter63=k;}
    if(!bad)pure.push(m);if(!badAfter63&&m>=64)beyondRaw.push(m);
    if(m>=64 && badAfter63)witnesses.push([m,badAfter63]);
  }
  return {raw,sourcePairs,physicallyCompatible,unique:primitive.size,allUnique:all.size,largestIndividualPrime,
    smallestNewMax:Math.min(...raw.map(b=>b.max)),maxPrefix,pure,beyondRaw,witnesses,
    smallest:raw.toSorted((a,b)=>a.max-b.max||a.side-b.side).slice(0,12)};
}

export function reconstructJoined(sources,desc,multiplier){
 const src=[[1,[[1,0,0,1,1]]],...sources], [i,j]=desc.sources.map(x=>x+1),
 [A,B]=[src[i],src[j]],[a,b]=desc.scales,g=desc.g,L=A[0]*a,tiles=[];
 if(L!==B[0]*b||multiplier<1)throw Error("incompatible heights");
 for(const [S,scale,offset] of [[A,a,0],[B,b,L]]){
  for(const [k,xi,yi,w,h] of S[1]){
    if(w!==k||h!==k)throw Error("non-square source piece");
    const q=multiplier*k*scale/g,x=multiplier*(offset+xi*scale)/g,y=2*multiplier*yi*scale/g;
    // The q by 2q domino splits into q by q-1 and q by q+1.
    if(![q,x,y].every(Number.isInteger)||q<2)throw Error("non-positive indexed tile");
    tiles.push([q-1,x,y,q,q-1],[q,x,y+q-1,q,q+1]);
  }
 }
 const side=multiplier*desc.side,total=tiles.reduce((a,t)=>a+t[3]*t[4],0);
 if(total!==side*side || new Set(tiles.map(t=>t[0])).size!==tiles.length)throw Error("duplicate indices or wrong area");
 for(let i=0;i<tiles.length;i++){
  let [k,x,y,w,h]=tiles[i];if(!((w===k&&h===k+1)||(w===k+1&&h===k))||x<0||y<0||x+w>side||y+h>side)throw Error("bad tile");
  for(let j=0;j<i;j++){const [,a,b,c,d]=tiles[j];if(x<a+c&&a<x+w&&y<b+d&&b<y+h)throw Error("overlap");}
 }
 return {side,tiles};
}

export function oddDonorCoverage(rawSources,windmills){
  const norm=new Map();
  function gcd(a,b){return b?gcd(b,a%b):a;}
  for(const board of windmills){const mask=BigInt(board.mask),ks=[];for(let i=1;i<=64;i++)if(mask&(1n<<BigInt(i-1)))ks.push(i);
    const g=ks.reduce(gcd),kk=ks.map(k=>k/g);norm.set(kk.join(","),{ks:kk,max:kk.at(-1),side:board.side/g});}
  const old=[...norm.values()];
  for(const row of rawSources)norm.set(row.ks.join(","),row);
  const templates=[...norm.values()],exception=[0,0],oddExamples=[];
  let pm=0;
  function prime(k){if(k<2)return false;for(let p=2;p*p<=k;p++)if(!(k%p))return false;return true;}
  for(const b of templates){
    const ev=b.ks.filter(k=>k%2===0),od=b.ks.filter(k=>k%2===1);
    if(!ev.length||!od.length)throw Error("unbounded odd exceptional case");
    for(const k of b.ks)if(k>pm&&prime(k))pm=k;
    for(const parity of [0,1]){const wrong=parity?Math.max(...ev):Math.max(...od);
      for(let g=1;g*wrong<=126;g+=2){if(g===1&&(b.ks[0]===1||b.ks.some((k,i)=>i&&k===b.ks[i-1]+1)))continue;
        exception[parity]=Math.max(exception[parity],g*b.max);}
    }
  }
  const limit=4*Math.max(pm,Math.ceil(exception[0]/2),63)+5,
    boards=[new Map(),new Map()],freshLow=new Map(),oldLow=new Set(),allLow=new Set();
  for(let bi=0;bi<templates.length;bi++){const b=templates[bi];
    for(let g=1;g*b.max<=limit;g++){
      if(g===1&&(b.ks[0]===1||b.ks.some((k,i)=>i&&k===b.ks[i-1]+1)))continue;
      let largest=g*b.max;
      const centers=b.ks.map(k=>g*k),m=centers.reduce((m,t)=>m|(3n<<BigInt(t-2)),0n);
      if(largest<=126){allLow.add(m);if(g%2===0&&bi<old.length)oldLow.add(m);else freshLow.set(m,[bi,g]);}
      for(const parity of [0,1])if(largest>126&&centers.every(c=>c<=126||c%2===parity))boards[parity].set(m,{m,largest,bi,g});
    }
  }
  for(const m of oldLow)freshLow.delete(m);
  const beyond=[],actual=[],failWitness=[];let highVisits=0;
  for(let n=127;n<=limit;n++){if(n*(n+1)*(n+2)/3%4!==0)continue;
    const p=n%2,target=((1n<<BigInt(n))-1n)^((1n<<126n)-1n),o=[...boards[p].values()].filter(b=>b.largest<=n);
    const available=o.reduce((v,b)=>v|b.m,0n);
    if((available&target)!==target){let gap=target&~available;const low=gap&-gap;failWitness.push([n,low.toString(2).length]);continue;}
    beyond.push(n);
    const cols=[];for(let j=127;j<=n;j++)cols.push([1n<<BigInt(j-1),o.filter(b=>(b.m&(1n<<BigInt(j-1)))!==0n)]);
    cols.sort((a,b)=>a[1].length-b[1].length);let found=0,usedMasks=new Set();
    function visit(used){highVisits++;
      const missing=target&~used;if(!missing){usedMasks.add(used);return;}
      let best=null;
      for(const [bit,opts] of cols)if(missing&bit){const res=opts.filter(b=>!(b.m&used));if(!res.length)return;if(!best||res.length<best.length)best=res;if(best.length===1)break;}
      for(const b of best)visit(used|b.m);
    }visit(0n);
    if(usedMasks.size){actual.push([n,[...usedMasks].map(m=>m.toString(16))]);}
  }
  return {old:old.length,templates:templates.length,maxPrime:pm,oddMultipliersExceptionalMax:exception,limit,
    highCandidates:boards.map(v=>v.size),lowBoards:[...allLow].map(m=>m.toString(16)),fresh:[...freshLow].map(([m,ref])=>[m.toString(16),ref]),
    oldLowSize:oldLow.size,beyond,actual,highVisits,failWitness};
}

export function scopedCover(encoded,extra,geometric){
  const bytes=Uint8Array.fromBase64(encoded.replace(/\s/g,"")),base=[],known=new Set();let cur=0n,delta=0n,shift=0n;
  for(const c of bytes){delta|=BigInt(c&127)<<shift;if(c&128){shift+=7n;continue;}if(!delta)throw Error("zero delta");
    cur+=delta;base.push(cur);known.add(cur);delta=shift=0n;}
  if(shift||base.length<1)throw Error("incomplete stream");const baseCount=base.length;
  for(const hex of extra){const m=BigInt("0x"+hex);if(!known.has(m)){base.push(m);known.add(m);}}
  const rawCount=base.length,fresh=geometric.fresh.map(([s])=>BigInt("0x"+s)).filter(m=>!known.has(m));
  for(const hex of geometric.lowBoards){const m=BigInt("0x"+hex);if(!known.has(m)){base.push(m);known.add(m);}}
  let visits=0,checks=0,lookups=0;const traces=[],winners=[];
  const bit=(i)=>1n<<BigInt(i),arrBits=Array.from({length:126},(_,i)=>bit(i));
  function cover(goal,avail){
    const local=avail.filter(m=>(m&~goal)===0n),set=new Set(local),cols=arrBits.map(b=>[b,local.filter(m=>(b&m)!==0n)]).filter(([b])=>(b&goal)!==0n).sort((a,b)=>a[1].length-b[1].length);
    let trail=[],seen=new Set();function rec(need){visits++;if(!need)return true;if(set.has(need)){trail.push(need);return true;}if(seen.has(need))return false;
      let best=null;
      for(const [b,cands]of cols)if(b&need){let good=[];for(const m of cands){checks++;if((m&~need)===0n)good.push(m);if(best&&good.length>=best.length)break;}
        if(!good.length){seen.add(need);return false;}if(!best||good.length<best.length)best=good;if(best.length===1)break;}
      if(!best)return false;for(let m of best){trail.push(m);if(rec(need^m))return true;trail.pop();}seen.add(need);return false;
    }lookups++;return rec(goal)?trail:null;
  }
  for(const first of fresh){
    const avail=base.filter(m=>!(m&first)),count=first.toString(2).length;let solved=0,tries=0;
    for(let n=count;n<=126;n++){if(n*(n+1)*(n+2)/3%4!==0)continue;const target=((1n<<BigInt(n))-1n)^first;if(!target)continue;tries++;const w=cover(target,avail);if(w){solved++;winners.push([n,[first,...w].map(m=>m.toString(16))]);}}
    traces.push({first:first.toString(16),eligibleAfterAnchor:avail.length,tries,solved});
  }
  for(const [n,sets]of geometric.actual)for(const used of sets){
    const m=BigInt("0x"+used),target=((1n<<BigInt(n))-1n)^m;
    if(target>>126n)throw Error("uncovered high suffix");const cand=base.filter(p=>(p&~target)===0n);const w=cover(target,cand);
    traces.push({high:n,used,eligibleAfterAnchor:cand.length,tries:1,solved:Number(w!==null)});if(w)winners.push([n,[m,...w].map(z=>z.toString(16))]);}
  return {baseCount,rawCount,combined:base.length,novelAnchorCount:fresh.length,traces,visits,checks,lookups,winners};
}

if(process.argv[1]&&path.resolve(process.argv[1])===fileURLToPath(import.meta.url)){
 const d=path.dirname(fileURLToPath(import.meta.url)),read=f=>fs.readFileSync(path.join(d,f),"utf8");
 const sources=read("perfect-square-seeds-21-24.jsonl").trim().split(/\r?\n/).map(JSON.parse),wind=JSON.parse(read("domino-windmill-64.json")).boards;
 const p=joinedSquaredBoards(sources,wind);let count=0,total=0;for(const v of p.raw){const b=reconstructJoined(sources,v,2);count+=b.tiles.length;total+=b.side*b.side;}
 const q=oddDonorCoverage(p.raw,wind),r=scopedCover(fs.readFileSync(path.join(d,"square-inventories-661564.delta")).toString("base64"),Object.keys(JSON.parse(read("N48-55-positive-catalogue.json")).geometry),q);
 console.log(JSON.stringify({sources:sources.length,positive:p.unique,primitive:p.allUnique,rectangles:count,total_area:total,largest_prime:q.maxPrime,oddExceptionalMax:q.oddMultipliersExceptionalMax,highAdmissible:q.actual.map(([n,v])=>[n,v.length]),cover:r}));
}
