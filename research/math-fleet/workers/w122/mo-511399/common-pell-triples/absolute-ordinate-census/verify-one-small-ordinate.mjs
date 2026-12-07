import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
const read=file=>JSON.parse(readFileSync(new URL(file,import.meta.url),'utf8'));
function compact(r){
 return [r.abc,r.marks,r.classes.map(q=>{
  if(q.method==='paired'&&Object.keys(q).length===4)return [0,...q.squarefree,q.orbit_pairs,q.max_index];
  if(q.method==='single'&&Object.keys(q).length===5)return [1,...q.squarefree,q.orbits,q.stage,q.modular_tests];
  return q;
 })];
}
function chartCensus(upper,minimum){
 const lp=new Uint32Array(upper+1);for(let p=2;p<=upper;p++)if(!lp[p])for(let m=p;m<=upper;m+=p)if(!lp[m])lp[m]=p;
 const gcd=(a,b)=>b?gcd(b,a%b):a,models=new Map;let factorizations=0,tests=0;
 for(let y=1;y<=upper;y++){
  const ds=[1];for(let z=y;z>1;){const p=lp[z];let e=0;while(z%p===0){z/=p;e++}const len=ds.length;for(let i=0,q=p;i<2*e;i++,q*=p)for(let j=0;j<len;j++)ds.push(ds[j]*q)}
  ds.sort((a,b)=>a-b);const sq=y*y;
  for(let i=1;i<ds.length;i++){const A=ds[i];if(A*A*A>=sq)break;const t=sq/A;
   for(let j=i+1;j<ds.length;j++){const B=ds[j];if(B*B>=t)break;if(t%B)continue;const C=t/B;factorizations++;
    const x=gcd(gcd(A-1,B-1),C-1),abc=[(A-1)/x,(B-1)/x,(C-1)/x],key=String(abc);
    if(minimum===1){if(!models.has(key))models.set(key,{abc,marks:[]});models.get(key).marks.push([x,y]);continue}
    if(x<minimum)continue;const marks=[];for(let z=1;z<x;z++){if(marks.length+(x-z)<minimum-1)break;const f=(1+abc[0]*z)*(1+abc[1]*z)*(1+abc[2]*z),r=Math.floor(Math.sqrt(f));tests++;if(r*r===f)marks.push([z,r])}
    if(marks.length>=minimum-1)models.set(key,{abc,marks:[...marks,[x,y]]});
   }
  }
 }
 return {factorizations,tests,models:[...models.values()]};
}
const original=chartCensus(300,1);
assert.equal(original.factorizations,4772);
const charts=original.models.map(z=>z.abc).sort((a,b)=>a[2]-b[2]||a[0]-b[0]||a[1]-b[1]);
assert.equal(charts.length,4748);
const ref=read('./one-small-ordinate-summary.json');
let total=0,squareclasses=0,marks=0;const frequency={};
for(const block of ref.chunks){
 const rows=read('./'+block.file);
 assert.equal(createHash('sha256').update(JSON.stringify(rows)).digest('hex'),block.sha256);assert.equal(rows.length,block.count);
 for(const row of rows){
  const [abc,points,fields]=row;assert.deepEqual(abc,charts[total++]);
  assert.deepEqual(compact(genericCover(abc)),row);
  for(const [xx,yy] of points){const x=BigInt(xx),y=BigInt(yy);assert(x>0n&&y>0n);assert.equal(abc.reduce((z,a)=>z*(1n+x*BigInt(a)),1n),y*y);}
  frequency[points.length]=(frequency[points.length]||0)+1;marks+=points.length;squareclasses+=fields.length;
 }
}
assert.deepEqual({charts:total,squareclasses,marks,frequency},ref.totals);console.log(JSON.stringify(ref.totals));
