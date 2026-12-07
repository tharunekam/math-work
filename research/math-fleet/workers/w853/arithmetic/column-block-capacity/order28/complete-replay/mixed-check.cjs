'use strict';
const fs=require('node:fs'),path=require('node:path');
function check(rows,api,refs,basePermanent,math) {
 let strict=0n,equality=0n,open=0n,leafCount=0;const keys=[],pCount=[];
 for(const item of rows){
  const {p,r,ends}=item,ref=refs.get((item.inner||[0,2,1]).join(','));if(!ref)throw Error('unverified reference');
  if(p.n!==28||p.analyticEnergy!=='reflection-scale-panel')throw Error('wrong order or energy set');
  const pref=(p.fixedPrefix||[p.first]).join(',');if(keys.some(k=>k===pref||k.startsWith(pref+',')||pref.startsWith(k+',')))throw Error('overlapping packets');keys.push(pref);
  const q=math.mixed(p,api,ref,basePermanent);if(JSON.stringify(q)!==JSON.stringify(r))throw Error('invalid mixed receipt');
  const left=new Set(p.open.map(v=>v.join(',')));let count=0;
  for(const w of ends){if(w.prefix.length!==27||!left.delete(w.prefix.join(',')))throw Error('endpoint not unresolved exactly once');
   const f=Array(28).fill(0);w.prefix.forEach((d,i)=>{f[d]=i+1;});
   const t=api.get('./four-block-certificate').tangent(f,w.weights,w.groups,basePermanent);
   if(t.status!=='bound'||t.base[0]<=t.base[1]||String(t.base[0]*1000000000000n/t.base[1]-1000000000000n)!==w.excessTrillionths)throw Error('invalid direct bound');count++;
  }
  strict+=BigInt(q.strict)+BigInt(count);equality+=BigInt(q.identity);open+=BigInt(q.open)-BigInt(count);leafCount+=q.leaves;
  pCount.push({prefix:pref,closedEndpoints:count,remainingOpen:String(BigInt(q.open)-BigInt(count))});
 }
 return {n:28,records:rows.length,strict:String(strict),identity:String(equality),open:String(open),leaves:leafCount,perPrefix:pCount};
}
module.exports={check};
if(require.main===module){const worker=path.resolve(process.argv[2]),dir=path.join(worker,'arithmetic/column-block-capacity'),data=JSON.parse(fs.readFileSync(process.argv[3],'utf8')),scripts=__dirname;
 const api={get:name=>require(path.join(dir,name)),check:require(path.join(dir,'verify-prefix-shard')).verifyShard};
 const pn=require(path.join(worker,'arithmetic/natural-normalized-21-169.json')).rows.find(v=>v.order===28).permanent;
 const exact=require(path.join(scripts,'exact-anchor.cjs')),mix=require(path.join(scripts,'mix.cjs')),refs=new Map();
 for(const ref of data.references){const again=exact.enumerate(28,ref.inner,api.get('./sparse-inner-minors').minor);
  if(JSON.stringify(again)!==JSON.stringify(ref))throw Error('invalid exact occupancy reference');refs.set(ref.inner.join(','),ref);}
 const result=check(data.rows,api,refs,pn,mix);if(JSON.stringify(result)!==JSON.stringify(data.receipt))throw Error('aggregate receipt mismatch');
 console.log(JSON.stringify(result));}
