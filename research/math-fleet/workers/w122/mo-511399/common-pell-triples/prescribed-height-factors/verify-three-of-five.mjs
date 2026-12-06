import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import * as paired from '../../projective-grids/complete-three-fibers.mjs';
import * as fields from '../../projective-grids/nine-unrestricted-fibers.mjs';
import * as single from '../../projective-grids/single-orbit-exponent-sieve.mjs';
import * as balanced from '../../projective-grids/balanced-pell-orbits.mjs';
const available={'complete-three-fibers.mjs':paired,'nine-unrestricted-fibers.mjs':fields,'single-orbit-exponent-sieve.mjs':single,'balanced-pell-orbits.mjs':balanced};
function reverseClass(H,original,modules,cap=12000,companion=null) {
 const {factor,solve,checkAll}=modules('complete-three-fibers.mjs'),{field,period}=modules('nine-unrestricted-fibers.mjs');
 const {firstSieve}=modules('single-orbit-exponent-sieve.mjs'),{balancedOrbits}=modules('balanced-pell-orbits.mjs');
 const kernel=n=>factor(n).reduce((v,[p,e])=>e%2?v*BigInt(p):v,1n);
 const ds=H.map(h=>{
  const z=1n+BigInt(h)*BigInt(original);
  if(z<=BigInt(Number.MAX_SAFE_INTEGER)) return kernel(Number(z));
  if(!companion||companion.length!==2) throw Error('Missing exact square class');
  const f=companion.map(a=>1n+BigInt(a)*BigInt(h));
  if(f.some(n=>n>BigInt(Number.MAX_SAFE_INTEGER))) throw Error('Companion exceeds exact factor range');
  const d=field(kernel(Number(f[0])),kernel(Number(f[1]))),t=modules('complete-three-fibers.mjs').root(z/d);
  if(t*t*d!==z)throw Error('Known complementary square class');
  return d;
 }),s=H.map(h=>kernel(h));
 const pairs=[[0,1],[0,2],[1,2]],fields=pairs.map(([i,j])=>field(field(s[i],s[j]),field(ds[i],ds[j])));
 const periods=fields.map(d=>period(d,cap));
 const row={X:H,ds:ds.map(String),D:fields.map(String),per:periods};
 if(fields.includes(1n)){const r=solve(H,row.ds,true),c=checkAll(H,[r],[row.ds]);return{H,original,ds:row.ds,fields:row.D,method:'split',solutions:r.sol,checks:c.pairs};}
 if(!Number.isFinite(Math.min(...periods)))return{H,original,ds:row.ds,fields:row.D,method:'unresolved'};
 const z=[...periods].sort((a,b)=>a-b);
 const omitted=periods.indexOf(Math.max(...periods)),center=[2,1,0][omitted],order=[center,...[0,1,2].filter(i=>i!==center)];
 const hh=order.map(i=>H[i]),dd=order.map(i=>row.ds[i]);
 if(z[1]<=1000&&2n*BigInt(hh[1])*BigInt(hh[2])!==BigInt(hh[0])*BigInt(hh[1]+hh[2])){try{const r=solve(hh,dd,true),c=checkAll(hh,[r],[dd]);return{H,original,ds:row.ds,fields:row.D,method:'paired',order,solutions:r.sol,checks:c.pairs};}catch(e){if(!String(e).includes('inconclusive precision'))throw e;}}
 let r;try{r=firstSieve(row,251,15,100000,balancedOrbits)}catch{r=firstSieve(row,65000,850,100000,balancedOrbits);}
 return{H,original,ds:row.ds,fields:row.D,method:'single',solutions:r.solutions,checks:r.work,orbits:r.orbits,stage:r.at};
}
const read=async path=>JSON.parse(await readFile(new URL(path,import.meta.url),'utf8'));
const rows=await read('./three-of-five-classes.json'),source=await read('../all-five-twist-pools/twist-inputs.json');
const newModels=new Set();let count=0;
for(const [i,model]of source.shapes.entries()){
 const abc=model.abc.map(Number), marks=model.marks.map(Number);let index=0;
 for(let h=2;h<5;h++)for(let j=1;j<h;j++)for(let k=0;k<j;k++){
  const H=[marks[k],marks[j],marks[h]];
  for(const a of abc){
   const wide=H.some(x=>1n+BigInt(x)*BigInt(a)>BigInt(Number.MAX_SAFE_INTEGER));
   const r=reverseClass(H,a,key=>available[key],wide?150000:3000,abc.filter(b=>b!==a));
   assert.deepEqual(r,rows[i][index++]);assert.ok(r.solutions.includes(String(a)));count++;
   for(const s of r.solutions){
    const z=abc.map(v=>v===a?BigInt(s):BigInt(v)).sort((x,y)=>x<y?-1:1);
    if(new Set(z).size===3&&String(z)!==String(abc))newModels.add(String(z));
   }
  }
 }
}
assert.equal(count,330);
assert.deepEqual([...newModels].sort(),['1,28440881,50555242668840','1,97,17480760']);
console.log(JSON.stringify({classes:count,newModels:[...newModels]}));
