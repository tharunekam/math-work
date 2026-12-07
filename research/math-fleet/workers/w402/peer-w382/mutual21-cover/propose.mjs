import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function matrixFromText(source) {
  const pairs = source.trim().split('\n').map(line => line.split(/\s+/).slice(0,2).map(BigInt));
  const columns=[];
  for (let step=1;3*step<90;step++) for (let start=0;start+3*step<90;start++) {
    if (start+step<45 && 45<=start+2*step) {
      columns.push([(1n<<BigInt(start))|(1n<<BigInt(start+step)),
        (1n<<BigInt(89-start-2*step))|(1n<<BigInt(89-start-3*step))]);
    }
  }
  const incidence=pairs.map(([left,right])=>columns.flatMap(([a,b],i)=>
    (left&a)===a && (right&b)===b ? [i] : []));
  if (columns.length!==337 || incidence.length!==4433 || incidence.reduce((n,r)=>n+r.length,0)!==60835)
    throw Error('physical matrix mismatch');
  return incidence;
}

function packingEngine(incidence,core) {
  const m=337,n=incidence.length;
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

function partition(engine,seed,target,prefix) {
  const prior=[306,333,6,0,336,180,335,203,319,221,305,269,328,248,329];
  const tree={},root=engine.copy(seed);
  for(let i=0;i<prefix.length;i++)engine.solve(root,prefix.slice(0,i+1),target-1);
  function visit(s,path) {
    const key=path.map(p=>p.join(':')).join(','),w=engine.witness(s,path);
    if(w.reward>(target-1-w.fixed)*w.capacity){tree[key]=w;return;}
    const fixed=new Map(path);
    const choices=Array.from(s.prices,(p,c)=>[c,p]).filter(([c,p])=>!fixed.has(c)&&0.03<p&&p<0.97);
    const score=([c,v])=>Math.abs(.52-v)-(prior.includes(c)?.13:0);
    choices.sort((a,b)=>score(a)-score(b));
    if(!choices.length||path.length>24)throw Error('branch subdivision required');
    const split=choices[0][0];tree[key]={split};
    for(const v of [0,1]) {
      const child=engine.copy(s),next=[...path,[split,v]];
      engine.solve(child,next,target-1);visit(child,next);
    }
  }
  visit(root,prefix);return tree;
}

const [input,optimal,targetRaw,prefixRaw,output]=process.argv.slice(2);
const data=readFileSync(input);
if(createHash('sha256').update(data).digest('hex')!=='881b2d36935980e53d4a015059e9dc40f62dce56042ee558a091d43b5ca34e7a')throw Error('input SHA-256');
const core = JSON.parse(readFileSync(optimal,'utf8')).dual.weights.map(row=>row[0]);
const engine=packingEngine(matrixFromText(data.toString('utf8')),core);
const state=engine.initial();
engine.solve(state,[],Infinity,4000);
const prefix=JSON.parse(prefixRaw), target=Number(targetRaw);
const tree=partition(engine,state,target,prefix);
writeFileSync(output,JSON.stringify({target,prefix,tree})+'\n');
