"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {packingData}=require("../packing.cjs");
const {extended,seed}=require("../../replay-rank-five-2p50.cjs");
function wideEngine(data) {
  const base=[3,5,7,19,31,223,607], first=base.reduce((x,y)=>x*BigInt(y),1n);
  function v2(x){let n=0;while(x%2===0){n++;x/=2}return n}
  const v0=base.reduce((s,p)=>s+v2(p+1),0), byP=new Map();
  const rows=[{p:223,support:[]},{p:607,support:[]},...data].sort((a,b)=>a.p-b.p);
  for(let i=0;i<rows.length;i++)byP.set(rows[i].p,i);
  const n=rows.length,support=rows.map(r=>r.support.map(p=>byP.get(p)??-1));
  const frequencies=new Int32Array(n),P=rows.map(x=>BigInt(x.p)),v=rows.map(x=>v2(x.p+1)),weights=rows.map((x,i)=>Number((P[i]**64n).toString(2).length)+64*v[i]);
  for(const aa of support)for(const ix of aa)if(ix>=0)frequencies[ix]++;
  const models=[];
  for(const mode of ['largest','smallest','frequent','infrequent']){const parent=new Int32Array(n),children=Array.from({length:n},()=>[]),pure=[];
    parent.fill(-2);
    for(let i=2;i<n;i++){const ss=support[i];if(!ss.length){parent[i]=-1;pure.push(i);continue}
      if(ss.includes(-1))continue;
      const j=mode==='largest'?ss.at(-1):mode==='smallest'?ss[0]:ss.reduce((a,b)=>(mode==='frequent'?frequencies[a]>frequencies[b]:frequencies[a]<frequencies[b])?a:b);
      if(j>=i)throw Error('non-increasing parent');parent[i]=j;children[j].push(i);
    }
    const path=new Int32Array(n);for(let i=n-1;i>=0;i--){for(const j of children[i])path[i]=Math.max(path[i],path[j]);path[i]+=weights[i]}
    const pureCache=new Map(),tipCache=Array.from({length:n},()=>new Map());
    function unconditional(threshold,tips){let value=pureCache.get(threshold);if(value===undefined){value=0;for(const j of pure)if(j>threshold)value+=path[j];pureCache.set(threshold,value)}
      for(const t of tips){const memo=tipCache[t];let x=memo.get(threshold);if(x===undefined){x=0;for(const j of children[t])if(j>threshold)x=Math.max(x,path[j]);memo.set(threshold,x)}value+=x}
      return value;
    }
    function restricted(threshold,tips,possible){const childMax=new Int32Array(n);let sum=0;
      for(let j=n-1;j>threshold;j--){if(!possible[j])continue;const x=weights[j]+childMax[j],p=parent[j];
        if(p<0){if(p===-1)sum+=x;continue}childMax[p]=Math.max(childMax[p],x);
      }
      for(const t of tips)sum+=childMax[t];return sum;
    }
    models.push({unconditional,restricted});
  }
  function floorIndex(x){let a=0,b=n;while(a<b){const m=(a+b)>>1;if(rows[m].p<=x)a=m+1;else b=m}return a-1}
  return function scan(profiles,minimum=0){let maximum=0,largestRaw=0,recomputed=0,above=0,witness=null,rawWitness=null;const remaining=[];
    for(const profile of profiles){const tips=new Set([byP.get(223),byP.get(607)]);let prod=first,valuation=v0,invalid=false;
      for(const x of profile){const j=byP.get(x);if(j===undefined){invalid=true;break}for(const s of support[j])tips.delete(s);tips.add(j);prod*=P[j];valuation+=v[j]}
      if(invalid)throw Error('unrecognized prefix '+profile.join(','));
      const prefix=989+prod.toString(2).length+valuation;
      const threshold=floorIndex(Math.max(minimum,profile.at(-1)));let raw=Infinity;
      for(const m of models)raw=Math.min(raw,m.unconditional(threshold,tips));
      let upper=prefix+Math.ceil(raw/64);
      if(upper>largestRaw){largestRaw=upper;rawWitness=profile}
      if(upper>=3329){recomputed++;const possible=new Uint8Array(n);for(const p of tips)possible[p]=1;
        for(let i=threshold+1;i<n;i++)if(i>=2&&support[i].every(p=>p>=0&&possible[p]))possible[i]=1;
        let z=Infinity;for(const m of models)z=Math.min(z,m.restricted(threshold,tips,possible));
        if(z>raw)throw Error('reachability increased the bound');upper=prefix+Math.ceil(z/64);
      }
      if(upper>maximum){maximum=upper;witness=profile}
      if(upper>=3329){above++;remaining.push({profile,minimum,bound:upper})}
    }
    return {count:profiles.length,maximum,largestRaw,recomputed,above,witness,rawWitness,remaining};
  };
}
function exactWide(data,profile,minimum=0,limit=1000000,cutoff=2**52-1){
 const base=[3,5,7,19,31,223,607],names=[{p:223,support:[]},{p:607,support:[]},...data].sort((a,b)=>a.p-b.p),idx=new Map(names.map((r,i)=>[r.p,i])),N=names.length;
 function v2(x){let n=0;while(x%2===0){n++;x/=2}return n}
 const supp=names.map(r=>r.support.map(t=>idx.get(t)??-1)),w=names.map(r=>(BigInt(r.p)**64n).toString(2).length+64*v2(r.p+1));
 let P=base.reduce((a,b)=>a*BigInt(b),1n),v=base.reduce((a,b)=>a+v2(b+1),0),startTips=new Set([idx.get(223),idx.get(607)]);
 for(const p of profile){const j=idx.get(p);for(const t of supp[j])startTips.delete(t);startTips.add(j);P*=BigInt(p);v+=v2(p+1)}
 const threshold=Math.max(minimum,profile.at(-1)),prefix=989+P.toString(2).length+v;
 let pool=[];const feasible=new Uint8Array(N);for(const a of startTips)feasible[a]=1;
 for(let i=2;i<N;i++)if(names[i].p>threshold&&supp[i].every(y=>y>=0&&feasible[y])){feasible[i]=1;pool.push(i)}
 const freq=new Int32Array(N);for(const j of pool)for(const t of supp[j])freq[t]++;
 const parents=[0,1,2,3].map(mode=>{const pp=new Int32Array(N);for(const j of pool){const a=supp[j];pp[j]=!a.length?-1:mode===0?a.at(-1):mode===1?a[0]:a.reduce((x,y)=>(mode===2?freq[x]>=freq[y]:freq[x]<=freq[y])?x:y)}return pp});
 let nodes=0,pruned=0,largestClear=0,exceeded=false,witness=null,limitHit=false;
 const T=BigInt(cutoff), lo=2n**43n;
 const cFactors=[2n**64n,13313n**6n,39937n**6n,lo**2n,lo**2n,lo**2n];
 const cNum=cFactors.reduce((a,b)=>a*(b+1n),(T+1n)**11n),cDen=cFactors.reduce((a,b)=>a*b,T**11n);
 const initialNumer=profile.reduce((s,q)=>s*(BigInt(q)+1n),4194304n),initialDenom=profile.reduce((s,q)=>s*BigInt(q),4196191n);
 let overAbundance=0,underAbundance=0;
 const selectable=new Uint8Array(N),caps=new Int32Array(N);
 function visit(a,tips,selected,cost,numer,denom){if(exceeded||limitHit)return;if(++nodes>limit){limitHit=true;return}
   if(numer>=denom){overAbundance++;return}selectable.fill(0);for(const t of tips)selectable[t]=1;
   for(let k=a;k<pool.length;k++){const j=pool[k];if(supp[j].every(t=>selectable[t]))selectable[j]=1}
   let maxNum=numer,maxDen=denom;for(let k=a;k<pool.length;k++){const j=pool[k];if(selectable[j]){const q=BigInt(names[j].p);maxNum*=q+1n;maxDen*=q}}
   if(maxNum*cNum<maxDen*cDen){underAbundance++;return}
   let opt=Infinity;
   for(const pp of parents){caps.fill(0);let rootSum=0;for(let k=pool.length-1;k>=a;k--){const j=pool[k];if(!selectable[j])continue;
     const u=w[j]+caps[j],parent=pp[j];if(parent===-1)rootSum+=u;else caps[parent]=Math.max(caps[parent],u);
   }for(const t of tips)rootSum+=caps[t];opt=Math.min(opt,rootSum)}
   let top=prefix+Math.ceil((cost+opt)/64);
   if(top<3329){pruned++;largestClear=Math.max(largestClear,top);return}
   for(;a<pool.length;a++){const j=pool[a],ss=supp[j];if(!ss.every(t=>tips.has(t)))continue;
     const ta=new Set(tips);for(const t of ss)ta.delete(t);ta.add(j);
     visit(a+1,ta,[...selected,j],cost+w[j],numer*(BigInt(names[j].p)+1n),denom*BigInt(names[j].p));if(exceeded||limitHit)return;
     visit(a+1,tips,selected,cost,numer,denom);return;
   }
   const actualP=selected.reduce((u,j)=>u*BigInt(names[j].p),P),actual=989+v+selected.reduce((s,j)=>s+v2(names[j].p+1),0)+actualP.toString(2).length;
   if(actual>=3329){exceeded=true;witness={additional:selected.map(j=>names[j].p),actual};}else{pruned++;largestClear=Math.max(largestClear,actual)}
 }
 visit(0,startTips,[],0,initialNumer,initialDenom);
 return {nodes,pruned,overAbundance,underAbundance,largestClear,potential:pool.length,exceeded,limitHit,witness};
}
function seedReceipt(i,model,seeds,packed,scan,cutoff=2**52-1){const z=model.boundedExtension(seeds.slice(i,i+1),23,2**50-1);function group(profiles,minimum){const summary=scan(profiles,minimum);summary.resolved=summary.remaining.map(q=>({profile:q.profile,minimum:q.minimum,initialUpper:q.bound,...exactWide(packed,q.profile,minimum,1000000,cutoff)}));delete summary.remaining;return summary}return {seed:i,full:group(z.fullRows,0),short:group(z.survivors,2**50-2)};}
const dat=packingData(JSON.parse(fs.readFileSync(path.join(__dirname,"../pool-52.json"),"utf8")).labels).rows;
const scan=wideEngine(dat);
if(require.main===module)for(const f of fs.readdirSync(__dirname).filter(x=>/^seeds-\d+-\d+\.json$/.test(x))){for(const row of JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8")))assert.deepEqual(seedReceipt(row.seed,extended,seed.kept,dat,scan),row);console.log(f);}
module.exports={wideEngine,exactWide,seedReceipt};
