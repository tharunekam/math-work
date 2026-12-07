"use strict";
function generate(load,stock,fast,prefix,budget) {
 const api=load({...stock,"four-block-certificate.js":fast}),n=32;
 const p=api.search(n,prefix[0],budget,31,prefix,api.energy),r=api.check(p);
 const naturalPermanent=api.get("./natural-normalized-21-169.json").rows.find(w=>w.order===n).permanent;
 return {n,naturalPermanent,p,r};
}
function stripe(api,packet,first,last){
 const p=packet.p,local=[],open=p.open.slice(),takeRegular=first===0;
 if(!Number.isInteger(first)||!Number.isInteger(last)||first<0||last<first||last>p.profiles.length)throw Error("range");
 for(const c of p.cuts){if(c.index!==undefined){
  if(c.index>=first&&c.index<last)local.push({...c,index:c.index-first});else open.push(c.prefix);
 }else if(takeRegular)local.push(c);else open.push(c.prefix);}
 const r=api.check({...p,profiles:p.profiles.slice(first,last),cuts:local,open});
 return {first,last,checkedLeaves:local.length,strict:r.strict,identity:r.identity,allLeaves:r.leaves};
}
function reconcile(packet,receipts){
 const p=packet.p,sorted=receipts.slice().sort((a,b)=>a.first-b.first);if(!sorted.length||!p.profiles.length&&sorted.length!==1)throw Error("stripe count");let hi=0,leaves=0,s=0n,e=0n;
 for(const r of sorted){if(r.first!==hi||r.last<=r.first&&p.profiles.length!==0||r.allLeaves!==p.cuts.length+p.open.length)throw Error("invalid partition");
 hi=r.last;leaves+=r.checkedLeaves;s+=BigInt(r.strict);e+=BigInt(r.identity);}
 if(hi!==p.profiles.length||leaves!==p.cuts.length||String(s)!==packet.r.strict||String(e)!==packet.r.identity)throw Error("inexact union");
 const pre=p.fixedPrefix||[p.first];let mass=1n;for(let j=2;j<=31-pre.length;j++)mass*=BigInt(j);const left=mass-s-e;if(String(left)!==packet.r.open)throw Error("incorrect open mass");return {prefix:pre,stockStrict:String(s),stockIdentity:String(e),stockOpen:String(left),stripes:sorted.length,stockLeaves:leaves};
}
module.exports={generate,stripe,reconcile};
