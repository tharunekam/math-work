#!/usr/bin/env node
// Independent receipt reconciliation; does NOT rerun the 94.9-billion-node DFS.
// Run with Node in the problem directory. Receipts are evidence of execution,
// not a Lean certificate. All finite enumerations here stop at depth seven.
const fs = require('node:fs');
const path = require('node:path');
const {createHash}=require('node:crypto');
const get=p=>JSON.parse(fs.readFileSync(path.join(__dirname,'receipts',p),'utf8'));
const assert=(b,msg)=>{if(!b)throw Error(msg)};
function b3(a){
 let s=new Set();
 for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){
  const x=a[i]+a[j]+a[k];if(s.has(x))return false;s.add(x)
 }
 return true
}
function children(a,p,q,strict=false){
 const n=a.length+1,high=Math.floor((p*n**3-Number(strict))/q),out=[];
 for(let x=a[a.length-1]+1;x<=high;x++){
  let b=[...a,x];if(b3(b))out.push(b)
 }
 return out
}
const same=(a,b)=>a.join(",")==b.join(",");
const [four,five,sub,six,neigh,refined,...shards]=[
 'depth17-four-prefix-03826.json','depth17-optimal16-five-prefix.json',
 'depth17-five-prefix-0382643.json','depth17-six-prefix-0382643107.json',
 'depth17-seven-prefix-neighbors.json','depth17-refined-seven-prefixes.json',
 ...Array.from({length:4},(_,i)=>'rank17-global-seven-tenths-shard-'+i+'.json')
].map(get);
let pool=[[0]],layerSizes=[1];
for(let i=2;i<=5;i++){pool=pool.flatMap(r=>children(r,7,10));layerSizes.push(pool.length)}
let f4=pool.filter(a=>same(a.slice(0,4),four.prefix)),f5=pool.filter(a=>same(a,five.prefix));
assert(same(layerSizes,[1,5,63,1429,43513])&&f4.length===34&&f5.length===1,'pool counts');
let complement=pool.filter(a=>!same(a.slice(0,4),four.prefix)&&!same(a,five.prefix));
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
let stride=7919;while(gcd(stride,complement.length)!==1)stride++;
const ordered=Array.from({length:complement.length},(_,i)=>complement[i*stride%complement.length]);
const poolHash=createHash('sha256').update(Buffer.from(ordered.flat())).digest('hex');
assert(poolHash===shards[0].pool_sha256,'pool SHA256');
assert(four.complete&&five.complete&&sub.complete&&six.complete,'delegated complete');
const above=x=>Array.isArray(x)&&10*x[0]>7*x[1];
assert(above(four.initial)&&above(five.initial)&&above(sub.initial)&&above(six.initial),'delegated strict cutoff');
assert(above(four.best.price)&&b3(four.best.row)&&four.best.row.length===17,'delegated witness');
assert(four.best.row.every((x,i)=>x*four.best.price[1]<=four.best.price[0]*(i+1)**3),'witness price');
const fourSix=new Map(four.completed_sixths.map(x=>[x.fifth+','+x.sixth,x]));
const done5=new Map(four.completed_fifths.map(x=>[x.fifth,x]));
let testedFourSix=0,testedFourSeven=0,testedInheritedSix=0,testedInheritedSeven=0;
for(const row of f4){
 const a=row[4];assert(done5.has(a),'missing fifth '+a);
 for(const r of children(row,7,10)){
  if(a===43){
   let e=sub.results.find(x=>same(x.seed,r));
   assert(e&&above(e.price),'missing inherited sixth '+r);testedInheritedSix++;
   if(r[5]===107){
    for(const t of children(r,7,10)){
     let y=six.results.find(x=>same(x.seed,t));
     assert(y&&above(y.price)&&above(y.initial),'missing inherited seventh '+t);testedInheritedSeven++
    }
   }else assert(above(e.initial),'missing inherited cutoff '+r);
  }else{
   let x=fourSix.get(a+','+r[5]);assert(x,'missing sixth '+r);testedFourSix++;
   let strict7=children(r,73,96,true);
   assert(x.sevenths===strict7.length,'seventh mismatch '+r);
   testedFourSeven+=strict7.length;
  }
 }
}
let strictFive6=children(five.prefix,73,96,true),strictFive7=strictFive6.flatMap(r=>children(r,73,96,true));
assert(strictFive7.length===five.rootCount&&five.completed===five.rootCount&&above(five.price)&&five.best===null,'second delegated count');
for(const x of five.inherited){
 const records=x.file.includes('neighbors')?neigh.records:refined.results;
 let y=records.find(y=>same(y.seed,x.seed));
 assert(y&&above(y.price)&&above(y.initial),'inherited threshold '+x.seed)
}
let visits=0,end=0;
for(let i=0;i<4;i++){
 let x=shards[i];
 assert(x.range[0]===end&&x.next_seed===x.range[1]&&x.complete&&x.row===null&&x.best==='700001/1000000','shard coverage');
 assert(x.pool_sha256===poolHash&&x.generated_cpp_sha256===shards[0].generated_cpp_sha256&&x.executable_sha256===shards[0].executable_sha256&&x.source_commit===shards[0].source_commit,'pins');
 end=x.range[1];visits+=x.nodes
}
assert(end===complement.length&&visits===94946041710,'end/visits');
for(let i=1;i<=17;i++)assert(Math.floor((700001*i**3-1)/1000000)===Math.floor(7*i**3/10),'inclusive cap mismatch');
console.log(JSON.stringify({layerSizes,all_roots:pool.length,four_roots:f4.length,five_roots:f5.length,complement:complement.length,poolHash,testedFourSix,testedFourSeven,testedInheritedSix,testedInheritedSeven,second_delegated_strict_seventh:strictFive7.length,inherited_sevenths:five.inherited.length,visits},null,2));
