import fs from "node:fs";
import zlib from "node:zlib";
import crypto from "node:crypto";
import {pathToFileURL} from "node:url";

export function skylineSearch(side,K,hrows,vrows,settings) {
  if(K.length>30 || K[K.length-1]>=side)throw Error("mask limits");
  const n=K.length, full=(1<<n)-1, {seed,draws,cap}=settings;
  let state=seed>>>0,rng=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296;};
  let stats={draws:0,compatible:0,exhausted:0,limited:0,nodes:0,areaPruned:0,edgePruned:0,minRemaining:n}, witness=null, near=null;
  const ubits=(j)=>1<<j, bitIndex=b=>31-Math.clz32(b);
  function fits(choices,b,f,touch) {
    let ans=[];for(const e of choices) if(!!(e[0]&b)===touch && (!touch || !!(e[1]&b)===f)) ans.push(e);return ans;
  }
  const sums=new Map(), projectionCache=new Map(), high=K.at(-1)+1, mask=(1n<<BigInt(side+1))-1n;
  function subsetLength(rem,L,hMax){
    if(!L)return true;if(L<0)return false;
    const ht=Math.min(hMax,high),key=rem*(high+1)+ht, goal=1n<<BigInt(L);
    let seen=sums.get(key);
    if(seen===undefined){
      seen=1n;
      for(let q=rem;q;q&=q-1){const j=bitIndex(q&-q),k=K[j],old=seen;
        if(k+1<=ht)seen|=old<<BigInt(k);
        if(j+1<n&&k<=ht)seen|=old<<BigInt(k+1);
        seen&=mask;
      }
      if(sums.size>120000)sums.clear();sums.set(key,seen);
    }
    return !!(seen&goal);
  }
  for(let trial=0;trial<draws;trial++){
    stats.draws++;
    const e=hrows[settings.bottomIndex===undefined?Math.floor(rng()*hrows.length):settings.bottomIndex],
          sk=new Uint16Array(side),coords=[],bottom=[];
    for(let q=e[0];q;q&=q-1)bottom.push(bitIndex(q&-q));
    if(settings.order)bottom.splice(0,bottom.length,...settings.order);
    else for(let i=bottom.length-1;i>0;i--){const a=Math.floor(rng()*(i+1));[bottom[a],bottom[i]]=[bottom[i],bottom[a]];}
    const leftBit=1<<bottom[0], rightBit=1<<bottom.at(-1);
    let right=vrows.filter(r=>(r[0]&e[0])===rightBit && ((r[1]^e[1])&rightBit)),
        left=vrows.filter(r=>(r[0]&e[0])===leftBit && ((r[1]^e[1])&leftBit)),
        top=hrows.filter(r=>(r[0]&e[0])===0);
    if(!left.length||!right.length||!top.length)continue;
    stats.compatible++;
    let x0=0;
    for(const j of bottom){const k=K[j],w=k+!!(e[1]&(1<<j)),h=2*k+1-w;sk.fill(h,x0,x0+w);coords.push([k,x0,0,w,h]);x0+=w;}
    if(x0!==side)throw Error("invalid bottom row");
    let steps=0,limited=false;
    function go(rem,le,ri,to){
      if(++steps>cap){limited=true;return false;}
      stats.nodes++;stats.minRemaining=Math.min(stats.minRemaining,n-coords.length);
      if(!rem){witness=coords.map(t=>t.slice());return true;}
      const segments=[];
      for(let a=0;a<side;){let b=a+1;while(b<side&&sk[b]===sk[a])b++;
        segments.push([a,b,sk[a]]);a=b;}
      let spans=projectionCache.get(rem);
      if(!spans){
        let hw=1n, vh=1n, weights=1n, tot=0;
        for(let q=rem;q;q&=q-1){const j=bitIndex(q&-q),k=K[j],sh=BigInt(k),sw=BigInt(k+1),v=(k+1)>>1;
          hw=(hw|(hw<<sh)|(j+1<n?hw<<sw:0n))&mask;
          vh=(vh|(vh<<sw)|(j+1<n?vh<<sh:0n))&mask;
          weights|=weights<<BigInt(v);tot+=v;
        }
        spans=[hw,vh,weights,tot];if(projectionCache.size>100000)projectionCache.clear();projectionCache.set(rem,spans);
      }
      const [hw,vh,weights,tot]=spans;
      const levels=new Set();let stripeX=0, stripeY=0;
      for(const [a,b,y] of segments){
        if(!(vh&(1n<<BigInt(side-y)))){stats.areaPruned++;return false;}
        if(y<side)levels.add(y);
        if((b-a)%2)stripeX+=(a%2?-1:1)*(side-y);
        if(y%2)stripeY-=b-a;
      }
      for(const y of levels){let span=0;for(const [a,b,h] of segments){
        if(h<=y)span+=b-a;else if(span){if(!(hw&(1n<<BigInt(span)))){stats.areaPruned++;return false;}span=0;}}
        if(span&&!(hw&(1n<<BigInt(span)))){stats.areaPruned++;return false;}}
      function possibleSigned(v){
        const t=tot+v;
        return Number.isInteger(t)&&t>=0&&t<=2*tot&&t%2===0&&!!(weights&(1n<<BigInt(t/2)));
      }
      if(!possibleSigned((stripeX+stripeY)/2)||!possibleSigned((stripeX-stripeY)/2)){stats.areaPruned++;return false;}
      let best=null,opts=null;
      // A still unused tile assigned to a vertical side needs enough headroom
      // above the occupied skyline throughout its known perpendicular width.
      // Ordered by width, its earliest permissible height is nondecreasing.
      // Scheduling edges in this order detects every forced idle interval.
      function compatibleSide(candidates,start,fromLeft){
        if(candidates.length>90 && steps%8!==1)return candidates;
        let mx=0,pos=0,release=new Uint16Array(high+1);
        for(let k=1;k<=high;k++){const x=fromLeft?pos:side-1-pos;pos++;mx=Math.max(mx,sk[x]);release[k]=mx;}
        return candidates.filter(([m,f])=>{
          let t=start;
          for(let q=rem&m;q;q&=q-1){
            const bit=q&-q,j=bitIndex(bit),v=!!(f&bit),w=K[j]+1-v,h=K[j]+v;
            if(t<release[w])return false;
            t+=h;
          }
          return t===side;
        });
      }
      le=compatibleSide(le,sk[0],true);if(!le.length){stats.edgePruned++;return false;}
      ri=compatibleSide(ri,sk[side-1],false);if(!ri.length){stats.edgePruned++;return false;}
      if(le.length*ri.length<=180){let ok=false;for(const l of le){for(const r of ri)if(!(l[0]&r[0])){ok=true;break;}if(ok)break;}
        if(!ok){stats.edgePruned++;return false;}
      }
      if(to.length<=60 && (steps%3===1 || to.length<=3)){
        const capacities=new Uint16Array(high+1);
        for(let i=0;i<side;i++){const e=side-sk[i];if(e>0)capacities[Math.min(high,e)]++;}
        for(let h=high-1;h>=0;h--)capacities[h]+=capacities[h+1];
        to=to.filter(([m,f])=>{
          let demand=0;
          for(let j=n-1;j>=0;j--){const bit=1<<j;if((m&rem&bit)!==0){
            const w=K[j]+!!(f&bit),h=2*K[j]+1-w;
            demand+=w;if(demand>capacities[h])return false;
          }}
          return true;
        });
        if(!to.length){stats.edgePruned++;return false;}
      }
      if(coords.length>n/2){let demand=0;
        for(let j=n-1;j>=0;j--)if(rem&(1<<j)){
          const k=K[j];demand+=k*(k+1);
          let room=0,run=0,runArea=0;
          for(let x=0;x<=side;x++){
            const h=x<side?side-sk[x]:0;
            if(h>=k){run++;runArea+=h;}else{if(run>=k)room+=runArea;run=runArea=0;}
          }
          if(room<demand){stats.areaPruned++;return false;}
        }
      }
      for(let a=0;a<side;){let b=a+1,y=sk[a];while(b<side&&sk[b]===y)b++;
        if(y<side&&(a===0||sk[a-1]>y)&&(b===side||sk[b]>y)){
          const span=b-a,ht=side-y;
          if(!subsetLength(rem,span,ht)){stats.areaPruned++;return false;}
          let moves=[];
          for(let q=rem;q;q&=q-1){const bit=q&-q,j=bitIndex(bit),k=K[j];
            for(let r=0;r<1+(j+1<n);r++){let w=k+r,h=k+1-r;
              if(w<=span&&h<=ht&&subsetLength(rem^bit,span-w,ht))moves.push([j,w,h]);}}
          if(!moves.length)return false;
          if(!best||moves.length<opts.length){best=[a,b,y];opts=moves;}}
        a=b;}
      if(!best)throw Error("skyline with no available minimum");
      if(settings.saveNear){
        let area=0,count=n-coords.length;for(let q=rem;q;q&=q-1){const k=K[bitIndex(q&-q)];area+=k*(k+1);}
        if(!near||area<near.missingArea||(area===near.missingArea&&count<near.count))
          near={missingArea:area,count,remaining:K.filter((_,j)=>rem&(1<<j)),bottom:e.slice(),order:bottom.slice(),tiles:coords.map(t=>t.slice())};
      }
      const [a,b,y]=best;
      for(let i=opts.length-1;i>0;i--){const j=Math.floor(rng()*(i+1));[opts[i],opts[j]]=[opts[j],opts[i]];}
      const fromRight=!!settings.alternateEnds && (steps%2===0);
      for(const [j,w,h] of opts){
        const k=K[j],bit=1<<j,x=fromRight?b-w:a,vl=!!(h-k),hl=!!(w-k);
        const el=fits(le,bit,vl,x===0);if(!el.length){stats.edgePruned++;continue;}
        const er=fits(ri,bit,vl,x+w===side);if(!er.length){stats.edgePruned++;continue;}
        const et=fits(to,bit,hl,y+h===side);if(!et.length){stats.edgePruned++;continue;}
        sk.fill(y+h,x,x+w);coords.push([k,x,y,w,h]);
        if(go(rem^bit,el,er,et))return true;
        coords.pop();sk.fill(y,x,x+w);if(limited)break;
      }
      return false;
    }
    if(go(full^e[0],left,right,top))break;
    if(limited)stats.limited++;else stats.exhausted++;
  }
  if(witness){
    let cells=new Uint8Array(side*side);const used=new Set();
    for(const [k,x,y,w,h] of witness){if(used.has(k)||!K.includes(k)||!((w==k&&h==k+1)||(w==k+1&&h==k))||x<0||y<0||x+w>side||y+h>side)throw Error("invalid witness");
      used.add(k);for(let i=y;i<y+h;i++)for(let j=x;j<x+w;j++){const p=i*side+j;if(cells[p])throw Error("overlap");cells[p]=1;}}
    if(used.size!==n||cells.includes(0))throw Error("gap");
  }
  return {stats,witness,near};
}

export function knownInput(side,coordinates) {
 let T=coordinates.map(t=>t.slice()).sort((a,b)=>a[0]-b[0]);if(T.at(-1)[3]!==T.at(-1)[0])T=T.map(([k,x,y,w,h])=>[k,y,x,h,w]);
 let rows=Array.from({length:4},()=>[0,0]),order=[];
 for(let j=0;j<T.length;j++){const [k,x,y,w,h]=T[j];[y===0,y+h===side,x===0,x+w===side].forEach((c,i)=>{if(c){rows[i][0]|=1<<j;if((i<2?w:h)>k)rows[i][1]|=1<<j;}});if(y===0)order.push([x,j]);}
 return {side,labels:T.map(t=>t[0]),h:rows.slice(0,2),v:rows.slice(2),order:order.sort((a,b)=>a[0]-b[0]).map(z=>z[1])};
}

function decode(table) {
  const raw = zlib.gunzipSync(Buffer.from(table.base64_gzip, "base64"));
  if (raw.length !== 16 * table.count || crypto.createHash("sha256").update(raw).digest("hex") !== table.sha256) throw Error("invalid oriented table");
  const rows = [];
  for (let i = 0; i < raw.length; i += 16) {
    if (raw.readUInt32LE(i + 4) || raw.readUInt32LE(i + 12)) throw Error("exceeds mask size");
    rows.push([raw.readUInt32LE(i), raw.readUInt32LE(i + 8)]);
  }
  return rows;
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  const [source, seedRaw, drawsRaw, capRaw] = process.argv.slice(2);
  const instance = JSON.parse(fs.readFileSync(source, "utf8"));
  const options = {seed: Number(seedRaw), draws: Number(drawsRaw), cap: Number(capRaw), alternateEnds: true, saveNear: true};
  if (![options.seed, options.draws, options.cap].every(Number.isInteger) || options.draws <= 0 || options.cap <= 0) throw Error("expected seed, positive draws and positive per-order node budget");
  console.log(JSON.stringify(skylineSearch(instance.side, instance.labels, decode(instance.horizontal), decode(instance.vertical), options)));
}
