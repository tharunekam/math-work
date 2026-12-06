function coreFormula(edges, width=45, k=20) {
  const rows=[], ids=Array.from({length:width+1},()=>[]);let variables=width;
  const cut=(i,j)=>j===0?true:j>i?false:ids[i][j];
  const emit=(xs)=>{const row=[];for(const [x,b] of xs){if(typeof x==='boolean'){if(x===b)return;}else row.push(b?x:-x);}rows.push(row)};
  for(let d=1;3*d<width;d++)for(let a=0;a+3*d<width;a++)rows.push([0,1,2,3].map(j=>-(a+j*d+1)));
  for(let i=0;i<width;i++)for(let j=0;j<Math.min(i+1,k);j++){
    const x=i+1,z=++variables;ids[i+1][j+1]=z;
    const a=cut(i,j+1),b=cut(i,j);
    emit([[a,false],[z,true]]);emit([[b,false],[x,false],[z,true]]);
    emit([[z,false],[a,true],[b,true]]);emit([[z,false],[a,true],[x,true]]);
  }
  rows.push([cut(width,k)]);
  for(const {mask} of edges){let row=[];for(let j=0;j<width;j++)if((BigInt(mask)>>BigInt(j))&1n)row.push(-j-1);rows.push(row);}
  return {variables,rows};
}

function resolutionSearch(formula,limit=200000){
  const {variables:n,rows}=formula,base=rows.length,clauses=[],parents=[];
  const bucket=Array.from({length:2*n+2},()=>[]), key=l=>l>0?2*l:2*(-l)+1;
  const trail=[],boundaries=[],value=new Int8Array(n+1),level=new Int32Array(n+1),reason=new Int32Array(n+1);
  const activity=new Float64Array(n+1),phase=new Int8Array(n+1);phase.fill(-1);
  let q=0,bump=1,restarts=0,decisions=0,conflicts=0,nextRestart=128;
  const val=l=>l>0?value[l]:-value[-l];
  function assign(l,why){const v=Math.abs(l),sign=l>0?1:-1;if(value[v])return value[v]===sign;value[v]=sign;phase[v]=sign;level[v]=boundaries.length;reason[v]=why;trail.push(l);return true;}
  function add(row,proof){const id=clauses.length;clauses.push(row.slice());if(proof)parents.push(proof);if(row.length>=2){bucket[key(row[0])].push(id);bucket[key(row[1])].push(id);}return id;}
  for(const row of rows){let id=add(row,null);if(row.length===1&&!assign(row[0],id))throw Error('contradictory initial unit');for(const l of row)activity[Math.abs(l)]+=0.00001;}
  function propagate(){while(q<trail.length){let wrong=-trail[q++],ws=bucket[key(wrong)];for(let p=0;p<ws.length;){const id=ws[p],c=clauses[id];if(c[0]===wrong){c[0]=c[1];c[1]=wrong;}if(c[1]!==wrong)throw Error('watch mismatch');
      if(val(c[0])===1){p++;continue;}
      let j=2;while(j<c.length&&val(c[j])===-1)j++;
      if(j<c.length){c[1]=c[j];c[j]=wrong;bucket[key(c[1])].push(id);ws[p]=ws[ws.length-1];ws.pop();continue;}
      if(val(c[0])===-1)return id;
      if(!assign(c[0],id))throw Error('inconsistent propagation');p++;
  }}return -1;}
  function back(levelTo){if(boundaries.length<=levelTo)return;const stop=boundaries[levelTo];for(let i=trail.length-1;i>=stop;i--)value[Math.abs(trail[i])]=0;trail.length=stop;q=stop;boundaries.length=levelTo;}
  function trim(last){let used=new Uint8Array(parents.length);used[last-base]=1;let out=[];for(let i=parents.length-1;i>=0;i--)if(used[i])for(const p of parents[i])if(p>=base)used[p-base]=1;let idx=new Int32Array(used.length);for(let i=0;i<used.length;i++)if(used[i]){idx[i]=base+out.length;out.push(parents[i].map(p=>p<base?p:idx[p-base]));}return {chains:out,decisions,conflicts,restarts};}
  while(conflicts<limit){let bad=propagate();if(bad<0){let variable=0;for(let i=1;i<=n;i++)if(!value[i]&&(!variable||activity[i]>activity[variable]))variable=i;if(!variable)return {sat:true,model:Array.from(value),conflicts};boundaries.push(trail.length);decisions++;assign(phase[variable]*variable,-1);continue;}
    conflicts++;const lev=boundaries.length,c=new Set(clauses[bad]),chain=[bad];let count=0;
    for(const l of c)if(level[Math.abs(l)]===lev)count++;
    const target=lev===0?0:1;let i=trail.length;
    while(count>target){let pivot;do{if(!i)throw Error('no pivot');pivot=trail[--i]}while(!c.has(-pivot));
      const v=Math.abs(pivot),id=reason[v];if(id<0||level[v]!==lev)throw Error('unjustified pivot');c.delete(-pivot);count--;chain.push(id);activity[v]+=bump;
      for(const l of clauses[id])if(l!==pivot&&!c.has(l)){if(c.has(-l))throw Error('tautology');c.add(l);if(level[Math.abs(l)]===lev)count++;}
    }
    if(!lev){if(c.size)throw Error('nonempty root');return trim(add([],chain));}
    const row=[...c].sort((a,b)=>level[Math.abs(b)]-level[Math.abs(a)]);if(level[Math.abs(row[0])]!==lev)throw Error('asserting clause');for(const l of row)activity[Math.abs(l)]+=bump;
    bump/=0.95;if(bump>1e75){for(let k=1;k<=n;k++)activity[k]*=1e-75;bump*=1e-75;}
    const to=row.length>=2?level[Math.abs(row[1])]:0;
    back(to);const id=add(row,chain);if(!assign(row[0],id))throw Error('learned assignment');
    if(conflicts===nextRestart){back(0);restarts++;nextRestart+=Math.min(1024,128+restarts*16);}
  }
  return {limit,conflicts,decisions,restarts};
}
function validateCoreResolution(core,edges,chains){
 const formula=coreFormula(edges),values=formula.rows.map(row=>{
   let yes=0n,no=0n;for(const l of row){const b=1n<<BigInt(Math.abs(l)-1);if(l>0)yes|=b;else no|=b;}return [yes,no];
 });
 const supports=new Set();
 for(const edge of edges){
   const{mask,a,d}=edge;let exact=0n;
   if(a<0||a>=45||d<=0||a+3*d<45||a+3*d>=90)throw Error('not a crossing progression');
   for(let j=0;j<4;j++){const p=a+j*d;if(p<45)exact|=1n<<BigInt(p);else if(!(BigInt(core)&(1n<<BigInt(p-45))))throw Error('unsupported right site');}
   if(exact!==BigInt(mask)||supports.has(mask))throw Error('inexact left edge');supports.add(mask);
 }
 let steps=0,max=0;
 for(const chain of chains){if(!chain.length||!chain.every(i=>Number.isInteger(i)&&i>=0&&i<values.length))throw Error('invalid parents');let [p,n]=values[chain[0]];
   for(const idx of chain.slice(1)){const[a,b]=values[idx],first=p&b,second=n&a;if((first!==0n)===(second!==0n))throw Error('ambiguous pivot');const common=first|second;if(common&(common-1n))throw Error('multiple pivots');
      p=(p|a)^common;n=(n|b)^common;if(p&n)throw Error('tautology');steps++;
   }
   max=Math.max(max,chain.length);values.push([p,n]);
 }
 if(!chains.length||values.at(-1).some(v=>v!==0n))throw Error('last clause is nonempty');
 return {variables:formula.variables,inputs:formula.rows.length,derived:chains.length,resolutions:steps,longest_chain:max,final_clause:[]};
}
function packCoreChains(chains){const bytes=[];function put(v){do{let x=v%128;v=Math.floor(v/128);bytes.push(x+(v?128:0));}while(v);}for(const c of chains){put(c.length);c.forEach(put);}return Uint8Array.from(bytes);}
function unpackCoreChains(bytes){let offset=0;function take(){let x=0,m=1;for(;;){if(offset>=bytes.length||m>2**42)throw Error('invalid varint');let b=bytes[offset++];x+=(b&127)*m;if(b<128){if(!b&&m>1)throw Error('long varint');return x;}m*=128;}}let c=[];while(offset<bytes.length){let n=take();if(!n||n>bytes.length-offset)throw Error('bad chain');let row=[];while(n--)row.push(take());c.push(row);}return c;}

import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
const directory=new URL('matrix/central-compatibility/resolution/',import.meta.url);
const key=Number(process.argv[2]);
assert(Number.isInteger(key) && key>=0 && key<4096);
const info=JSON.parse(readFileSync(new URL(key+'.json',directory)));
const pieces=info.parts.map(name=>{
  const data=readFileSync(new URL(name,directory));
  return name.endsWith('.b64')?Buffer.from(data.toString('ascii').trim(),'base64'):data;
});
const data=Buffer.concat(pieces);
assert.equal(data.length,info.bytes);
assert.equal(createHash('sha256').update(data).digest('hex'),info.sha256);
const chains=unpackCoreChains(data);
const result=validateCoreResolution(key,info.edges,chains);
for(const [name,value] of Object.entries(result))assert.deepEqual(info[name],value);
if(process.argv.includes('--regenerate')){
  const fresh=resolutionSearch(coreFormula(info.edges));
  assert.deepEqual(Buffer.from(packCoreChains(fresh.chains)),data);
}
console.log(JSON.stringify({core:key,...result}));
