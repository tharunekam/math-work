'use strict';
function join31kernel(source,normal,fast,expected,options={}) {
 const {p:packet,r:parent}=source,fac=n=>Array.from({length:n},(_,i)=>BigInt(i+1)).reduce((a,b)=>a*b,1n);
 const P=BigInt(normal.get('../natural-normalized-21-169.json').rows.find(r=>r.order===31).permanent);
 function same(x,y){if(JSON.stringify(x)!==JSON.stringify(y))throw Error('certificate disagreement')}
 if(BigInt(parent.strict)!==BigInt(expected.parentStrict)||BigInt(parent.open)!==BigInt(expected.parentOpen)||String(P)!==expected.natural)throw Error('input scope');
 const fixed=normal.check({...packet,profiles:[],cuts:packet.cuts.filter(c=>c.index===undefined),open:[...packet.open,...packet.cuts.filter(c=>c.index!==undefined).map(c=>c.prefix)]});
 let partial=BigInt(fixed.strict),min=null;
 const stripes=[];for(let lo=0;lo<packet.profiles.length;lo+=100){
   const hi=Math.min(lo+100,packet.profiles.length),sel=packet.cuts.filter(c=>Number.isInteger(c.index)&&lo<=c.index&&c.index<hi);
   const strict=sel.reduce((s,c)=>s+fac(30-c.prefix.length),0n),rmin=String(expected.stockRangeMinimaTrillionths[lo/100]);
   if(options.fullParent){
     const cuts=sel.map(c=>({...c,index:c.index-lo})), open=packet.open.concat(packet.cuts.filter(c=>!(lo<=c.index&&c.index<hi)).map(c=>c.prefix));
     const r=normal.check({...packet,profiles:packet.profiles.slice(lo,hi),cuts,open});
     if(r.strict!==String(strict)||r.leastBlockLogLowerTrillionths!==rmin||r.references!==hi-lo||r.identity!=='0')throw Error('original stock stripe');
   }
   partial+=strict;if(min===null||BigInt(rmin)<min)min=BigInt(rmin);stripes.push({lo,hi,strict:String(strict),minimumTrillionths:rmin});
 }
 if(String(partial)!==parent.strict||String(min)!==parent.leastBlockLogLowerTrillionths||stripes.length!==24)throw Error('parent join');
 const endpoints=[],descendants=[],packets=[];let leafCount=0,total=partial;
 for(const prefix of packet.open){
   if(prefix.length===30){
     const labels=Array(31).fill(0);prefix.forEach((d,i)=>labels[d]=i+1);
     const v=expected.terminals[endpoints.length],direct={permanent:v[0],near:v[1],tail:v[2],peak:v[3]};
     if(options.fullEndpoints)same(normal.get('./two-ended-permanent').exact(31,labels),direct);
     if(BigInt(direct.permanent)<=P)throw Error('endpoint comparison');endpoints.push({prefix,labels,direct,excessTrillionths:String((BigInt(direct.permanent)-P)*10n**12n/P)});total++;
   }else{
     const p=fast.search(31,3,900,30,prefix,fast.energy),r=normal.check(p);same(r,fast.check(p));
     if(r.open!=='0'||r.identity!=='0'||BigInt(r.strict)!==fac(30-prefix.length))throw Error('descendant');
     descendants.push(r);packets.push({p,r});leafCount+=r.leaves;total+=BigInt(r.strict);
   }
 }
 if(descendants.length!==53||leafCount!==206||endpoints.length!==2||String(total)!==expected.total||total!==fac(28))throw Error('incomplete sector');
 return {receipt:{order:31,prefix:[3,1],parent:expected.partialParent,originalParentStripes:stripes,fixed,partialStrict:parent.strict,endpoints,descendants,leafCount,strict:String(total),identity:'0',open:'0'},packets};
}
module.exports={join31kernel};
if (require.main===module) {
  const path=require('node:path'),fs=require('node:fs'),assert=require('node:assert/strict');
  const root=path.resolve(__dirname,'../../../..');
  const loader=require(path.join(root,'order32/full-and-inner-frontier/loader.js'));
  const files=require(path.join(root,'order32/full-and-inner-frontier/stock-inputs.json'));
  const fast=fs.readFileSync(path.join(root,'shared-first-minors/four-block-common-denominator.js'),'utf8');
  const full=process.argv.includes('--full');
  const output=join31kernel(require('../1.json'),loader(files),loader({...files,'four-block-certificate.js':fast}),require('./measured-inputs.json'),{fullParent:full,fullEndpoints:true});
  assert.deepEqual(output.receipt,require('./complete.json'));assert.deepEqual(output.packets,require('./descendants.json'));
  console.log(JSON.stringify({order:31,first:3,second:1,strict:output.receipt.strict,open:'0',originalParentRegenerated:full}));
}
