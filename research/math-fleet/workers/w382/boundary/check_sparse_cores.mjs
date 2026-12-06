/** Check fixed physical right sites against every left subset of the requested size. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {exactCap23} from './raw_split.mjs';

function makeCoreOracle(small, demand = 20, layout = 'halves') {
  assert(Number.isInteger(demand) && demand >= 1 && demand <= 45);
  assert(layout === 'halves' || layout === 'parity');
  const variable = layout === 'halves' ? p => p < 45 : p => p % 2 === 1;
  const variableIndex = layout === 'halves' ? p => p : p => (p-1)/2;
  const fixedIndex = layout === 'halves' ? p => p-45 : p => p/2;
  const geometry = [];
  for (let a=0; a<90; a++) for(let d=1; a+3*d<90; d++) {
    const points=[a,a+d,a+2*d,a+3*d];
    const left=points.filter(variable).map(variableIndex);
    if (left.length === 0) continue;
    const right=points.filter(p=>!variable(p)).reduce((m,p)=>m+2**fixedIndex(p),0);
    const extras=left.slice(2).reduce((m,p)=>m+2**p,0);
    geometry.push({a,d,trigger:left[1]??-1, low:extras|0,high:Math.floor(extras/2**32),
      ban: 2**left[0], rl:right|0,rh:Math.floor(right/2**32)});
  }
  const mask=Array.from({length:46},(_,n)=>(1n<<BigInt(n))-1n), cache=new Map();
  function capacity(word,n){
    if(n<=20)return small[word];
    const lo=word%1048576, size=n%20 || 20;
    let forward=small[lo]+small[Math.floor(word/1048576)%1048576],reverse=small[word%2**size]+small[Math.floor(word/2**size)%1048576];
    if(n>40){forward+=small[Math.floor(word/2**40)];reverse+=small[Math.floor(word/2**(size+20))];}
    return Math.min(forward,reverse);
  }
  return function search(core){
    if(cache.has(core))return cache.get(core);
    const groups=Array.from({length:45},()=>[]);
    const lo=core|0,hi=Math.floor(core/2**32);
    let initial=0n;
    for(const r of geometry) if((lo&r.rl)===r.rl&&(hi&r.rh)===r.rh) {
      if(r.trigger<0){initial|=BigInt(r.ban);continue;}
      groups[r.trigger].push([r.low,r.high,BigInt(r.ban)]);
    }
    let nodes=0,left=null;
    function go(n,prior,banned,need){
      nodes++;
      if(need===0){left=prior;return true;}
      if(capacity(Number(mask[n]&~banned),n)<need)return false;
      const j=n-1;
      if(go(j,prior,banned,need))return true;
      if((banned>>BigInt(j))&1n)return false;
      const next=prior+2**j,l=next|0,h=Math.floor(next/2**32);
      let b=banned;
      for(const [required,top,ex] of groups[j])if((l&required)===required&&(h&top)===top)b|=ex;
      return go(j,next,b,need-1);
    }
    go(45,0,initial,demand);
    if(left!==null){
      let full=BigInt(left)|(BigInt(core)<<45n);
      if (layout === 'parity') {
        full=0n;
        for(let j=0;j<45;j++) {
          if(Math.floor(core/2**j)%2) full |= 1n<<BigInt(2*j);
          if(Math.floor(left/2**j)%2) full |= 1n<<BigInt(2*j+1);
        }
      }
      if(BigInt(left).toString(2).replaceAll('0','').length!==demand)throw Error('population');
      for(let d=1n;3n*d<90n;d++)if(full&(full>>d)&(full>>(2n*d))&(full>>(3n*d)))throw Error('invalid survivor');
    }
    const r={nodes,left,initial:Number(initial)};cache.set(core,r);return r;
  };
}

function coverSparse(data,search) {
  const catalog=[], splits=[];
  const inter=ws=>Number(ws.reduce((a,w)=>a&BigInt(w),(1n<<45n)-1n));
  function section(words) {
    const core=inter(words),r=search(core);
    if(r.left===null){catalog.push({core,words,nodes:r.nodes});return;}
    const left=BigInt(r.left), rows=new Map();
    for(let a=0;a<45;a++)for(let d=1;a+3*d<90;d++){
      const positions=[a,a+d,a+2*d,a+3*d];
      if(positions[3]<45||!positions.filter(p=>p<45).every(p=>left&(1n<<BigInt(p))))continue;
      const part=positions.filter(p=>p>=45).reduce((m,p)=>m|(1n<<BigInt(p-45)),0n);
      if((BigInt(core)&part)===part)throw Error('witness meets a forbidden progression');
      const members=words.filter(w=>(BigInt(w)&part)===part);
      if(members.length&&members.length<words.length&&!rows.has(Number(part)))rows.set(Number(part),members);
    }
    if(!words.every(w=>[...rows.values()].some(ws=>ws.includes(w))))throw Error('surviving right word');
    splits.push({core,left:r.left,nodes:r.nodes});
    let remain=new Set(words);
    while(remain.size){let chosen=null;for(const ws of rows.values()){const seen=ws.filter(w=>remain.has(w));if(!chosen||seen.length>chosen.length)chosen=seen;}
      if(!chosen?.length)throw Error('uncovered word');section(chosen);for(const w of chosen)remain.delete(w);}
  }
  for(const row of data)if(row.words.length)section(row.words);
  return {catalog,splits};
}

function minimizeRight(core,search,order) {
  const witnesses=[];
  let active=BigInt(core);
  for(const position of order){
    const bit=1n<<BigInt(position);
    if(!(active&bit))continue;
    const reduced=Number(active^bit),result=search(reduced);
    if(result.left===null){active=BigInt(reduced);}
    else witnesses.push({position,left:result.left});
  }
  const value=Number(active),whole=search(value);
  if(whole.left!==null)throw Error('invalid final mask');
  return {core:value,nodes:whole.nodes,initial:whole.initial,witnesses};
}

export {makeCoreOracle, coverSparse, minimizeRight};

const here = name => JSON.parse(readFileSync(new URL(name, import.meta.url), 'utf8'));
if (process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
  const search = makeCoreOracle(exactCap23().subarray(0, 2**20));
  const original = here('matrix/sparse-central-tails.json');
  const result = coverSparse(original, search);
  assert.deepEqual(result, here('matrix/sparse-central-cores.json'));
  const words = result.catalog.flatMap(c => c.words).sort((a,b) => a-b);
  assert.deepEqual(words, original.flatMap(c => c.words).sort((a,b) => a-b));
  assert.equal(words.length, 1303);
  console.log(JSON.stringify({cores:result.catalog.length, physical_words:words.length,
    nodes:result.catalog.reduce((n,r)=>n+r.nodes,0), separating_examples:result.splits.length}));
}
