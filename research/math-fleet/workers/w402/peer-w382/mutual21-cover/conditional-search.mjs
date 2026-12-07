import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function packingEngine(incidence,core,m) {
  const n=incidence.length;
  function initial() {
    const basis=Int32Array.from({length:m},(_,i)=>-1-i);
    const prices=new Float64Array(m);
    const values=Float64Array.from({length:m},(_,i)=>1+((i*5303)%307)*1e-8);
    const inverse=new Float64Array(m*m);
    for (let i=0;i<m;i++) inverse[i*m+i]=1;
    return {basis,prices,values,inverse};
  }
  function copy(s) {
    return {basis:s.basis.slice(),prices:s.prices.slice(),values:s.values.slice(),inverse:s.inverse.slice()};
  }
  function witness(s,path) {
    const weight=[],capacities=new Array(m).fill(0),fixed=new Map(path);
    let residual=0,present=0,capacity=0;
    for (let i=0;i<m;i++) {
      const row=s.basis[i];
      if(row<0 || row>=n || s.values[i]<1.1e-8)continue;
      const v=Math.floor(1e8*s.values[i]);
      if(!Number.isSafeInteger(v)||v<=0)throw Error('invalid integer weight');
      weight.push([row,v]); residual+=v;
      for(const col of incidence[row])capacities[col]+=v;
    }
    for(let c=0;c<m;c++) {
      if(fixed.get(c)===1){present++;residual-=capacities[c];}
      else if(!fixed.has(c))capacity=Math.max(capacity,capacities[c]);
    }
    if(!Number.isSafeInteger(residual)||!Number.isSafeInteger(capacity))throw Error('integer range');
    return {weight,reward:residual,capacity,fixed:present};
  }
  function solve(s,path,cutoff,limit=700) {
    const {basis,prices,values,inverse}=s;
    const pool=new Set(core);
    for(const row of basis)if(row>=0 && row<n)pool.add(row);
    const direction=new Float64Array(m);
    for(let turn=0;turn<limit;turn++) {
      if(turn && turn%8===0 && cutoff<Infinity) {
        const w=witness(s,path);
        if(w.reward>(cutoff-w.fixed)*w.capacity)return;
      }
      let entry=null,rate=1e-7;
      for(const r of pool) {
        let reduced=1; for(const c of incidence[r])reduced-=prices[c];
        if(reduced>rate){entry=r;rate=reduced;}
      }
      for(const [c,taken] of path) {
        const reduced=taken?1-prices[c]:prices[c];
        if(reduced>rate){entry=n+2*c+1-taken;rate=reduced;}
      }
      for(let c=0;c<m;c++)if(-prices[c]>rate){entry=-c-1;rate=-prices[c];}
      if(entry===null) {
        const missing=[];
        for(let row=0;row<n;row++)if(!pool.has(row)) {
          let reduced=1;for(const c of incidence[row])reduced-=prices[c];
          if(reduced>1e-5)missing.push([row,reduced]);
        }
        if(!missing.length)return;
        missing.sort((a,b)=>b[1]-a[1]);
        for(const [r] of missing.slice(0,10))pool.add(r);
        [entry,rate]=missing[0];
      }
      if(entry>=0 && entry<n) {
        for(let i=0;i<m;i++){let total=0;for(const c of incidence[entry])total+=inverse[i*m+c];direction[i]=total;}
      } else {
        const c=entry<0?-entry-1:Math.floor((entry-n)/2);
        const sign=entry>=n&&(entry-n)%2 ? -1 : 1;
        for(let i=0;i<m;i++)direction[i]=sign*inverse[i*m+c];
      }
      let leave=-1,ratio=Infinity;
      for(let i=0;i<m;i++)if(direction[i]>1e-7 && values[i]/direction[i]<ratio) {
        leave=i;ratio=values[i]/direction[i];
      }
      if(leave<0)throw Error('unbounded numerical proposal');
      const pivot=direction[leave],base=leave*m;
      values[leave]/=pivot;
      for(let c=0;c<m;c++)inverse[base+c]/=pivot;
      for(let i=0;i<m;i++)if(i!==leave && Math.abs(direction[i])>1e-13) {
        const k=direction[i];values[i]-=k*values[leave];
        for(let c=0;c<m;c++)inverse[i*m+c]-=k*inverse[base+c];
      }
      for(let c=0;c<m;c++)prices[c]+=rate*inverse[base+c];
      basis[leave]=entry;
    }
  }
  return {initial,copy,witness,solve};
}

function searchConditional(inc, fixedList, target, maxNodes) {
  const fixed=new Set(fixedList);
  const ids=inc.flatMap((r,i)=>r.some(c=>fixed.has(c))?[]:[i]);
  const colIds=[...new Set(ids.flatMap(i=>inc[i]))].sort((a,b)=>a-b);
  const byId=new Map(colIds.map((c,k)=>[c,k]));
  const sub=ids.map(i=>inc[i].map(c=>byId.get(c)));
  const engine=packingEngine(sub,ids.map((_,i)=>i),colIds.length);
  const seed=engine.initial(), remaining=target-fixed.size, tree={};
  const cutoff=remaining-1;
  engine.solve(seed,[],Infinity,4000);
  let count=0,solution=null,truncated=false;
  const firstBound=engine.witness(seed,[]);
  function go(state,path) {
    if(count>=maxNodes||solution||truncated){truncated=true;return;}
    count++;
    const name=path.map(([c,v])=>colIds[c]+':'+v).join(',');
    const proof=engine.witness(state,path);
    if(proof.reward>(cutoff-proof.fixed)*proof.capacity){
      proof.weight=proof.weight.map(([r,w])=>[ids[r],w]);tree[name]=proof;return;
    }
    const assignments=new Map(path);
    const selectors=new Set(fixedList);
    for(const [c,on] of path)if(on)selectors.add(colIds[c]);
    for(let c=0;c<colIds.length;c++)if(!assignments.has(c)&&state.prices[c]>.999999)selectors.add(colIds[c]);
    if(selectors.size<target && inc.every(r=>r.some(c=>selectors.has(c)))){
      solution=[...selectors].sort((a,b)=>a-b);return;
    }
    const candidates=Array.from(state.prices,(v,i)=>[i,v]).filter(([i,v])=>!assignments.has(i)&&v>.03&&v<.97);
    if(!candidates.length){truncated=true;return;}
    candidates.sort((a,b)=>Math.abs(.51-a[1])-Math.abs(.51-b[1]));
    const c=candidates[0][0];tree[name]={split:colIds[c]};
    for(const val of [0,1]) {
      if(truncated||solution)return;
      const next=engine.copy(state),extended=[...path,[c,val]];
      engine.solve(next,extended,cutoff,1000);go(next,extended);
    }
  }
  go(seed,[]);
  return {solution,truncated,count,initial:firstBound.reward/firstBound.capacity,
    proof:solution||truncated?null:{fixed_columns_present:fixedList,minimum_additional_columns:remaining,
      target_total:target,physical_data_sha256:'881b2d36935980e53d4a015059e9dc40f62dce56042ee558a091d43b5ca34e7a',tree}};
}

const [physicalPath, warmPath, indexText, output, limitText] = process.argv.slice(2);
const raw = readFileSync(physicalPath);
if (createHash('sha256').update(raw).digest('hex') !== '881b2d36935980e53d4a015059e9dc40f62dce56042ee558a091d43b5ca34e7a') throw Error('physical input changed');
const original = JSON.parse(readFileSync(warmPath)).complete;
const columns = [];
for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++)if(a+d<45&&45<=a+2*d)columns.push({code:32*a+d,left:1n<<BigInt(a)|1n<<BigInt(a+d),right:1n<<BigInt(89-a-2*d)|1n<<BigInt(89-a-3*d)});
const ids = original[0].filter(c=>original.every(x=>x.includes(c))).map(c=>columns.findIndex(a=>a.code===c)).sort((a,b)=>a-b);
if(ids.length!==24||ids.some(c=>c<0))throw Error('shared 24-column set changed');
const pairs=raw.toString('utf8').trim().split('\n').map(line=>line.split(/\s+/).slice(0,2).map(BigInt));
const inc=pairs.map(([l,r])=>columns.flatMap((v,c)=>(l&v.left)===v.left&&(r&v.right)===v.right?[c]:[]));
const drop=JSON.parse(indexText);
if(!Array.isArray(drop)||new Set(drop).size!==drop.length||drop.some(x=>!ids.includes(x)))throw Error('invalid omitted indices');
const result=searchConditional(inc,ids.filter(c=>!drop.includes(c)),35,Number(limitText||200));
writeFileSync(output,JSON.stringify(result)+'\n');
