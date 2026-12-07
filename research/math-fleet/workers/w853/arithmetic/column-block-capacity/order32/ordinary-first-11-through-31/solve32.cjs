'use strict';
function solve(load,stock,fastSource,prefix,max=15000) {
 const normal=load(stock),candidate=load({...stock,'four-block-certificate.js':fastSource}),n=32;
 const p=candidate.search(n,prefix[0],max,31,prefix,normal.energy),r=candidate.check(p),actual=normal.check(p);
 if(JSON.stringify(actual)!==JSON.stringify(r))throw Error('original search receipt differs');
 const P=normal.get('./natural-normalized-21-169.json').rows.find(x=>x.order===n).permanent;
 const fast=candidate.get('./four-block-certificate'),old=normal.get('./four-block-certificate'),ends=[];
 for(const word of p.open){if(word.length!==31)continue;const f=Array(n).fill(0);word.forEach((d,i)=>f[d]=i+1);const weights=fast.columnWeights(f);for(const g of [[11,5,5,11],[8,5,3,3,5,8],[8,4,3,2,3,4,8],[5,4,4,3,3,4,4,5]]){const v=fast.tangent(f,weights,g,P);if(v.status!=='bound'||v.base[0]<=v.base[1])continue;const a=old.tangent(f,weights,g,P);if(a.status!=='bound'||a.base[0]*v.base[1]!==v.base[0]*a.base[1])throw Error('terminal ratio differs');ends.push({prefix:word,weights,groups:g,excessTrillionths:String(a.base[0]*1000000000000n/a.base[1]-1000000000000n)});break;}}
 return {n,naturalPermanent:P,p,r,ends,certified:{prefix,leaves:r.leaves,strict:String(BigInt(r.strict)+BigInt(ends.length)),identity:r.identity,open:String(BigInt(r.open)-BigInt(ends.length))}};
}
module.exports={solve};
