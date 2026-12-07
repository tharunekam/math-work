"use strict";
function shards(packet,width=64){if(!Number.isInteger(width)||width<1)throw Error("positive stripe width required");const out=[{special:true}];for(let lo=0;lo<packet.profiles.length;lo+=width)out.push({lo,hi:Math.min(lo+width,packet.profiles.length)});return out;}
function project(p,part){
 const meta=part.special===true;if(!meta&&!(Number.isInteger(part.lo)&&Number.isInteger(part.hi)&&0<=part.lo&&part.lo<part.hi&&part.hi<=p.profiles.length))throw Error("profile stripe");
 const cuts=[],open=p.open.slice();
 for(const c of p.cuts){const index=c.index;if(index!==undefined&&(!Number.isInteger(index)||index<0||index>=p.profiles.length))throw Error("invalid original profile");
  if(meta&&index===undefined)cuts.push(c);
  else if(!meta&&index!==undefined&&index>=part.lo&&index<part.hi)cuts.push({...c,index:index-part.lo});
  else open.push(c.prefix);}
 return {...p,profiles:meta?[]:p.profiles.slice(part.lo,part.hi),cuts,open};
}
function checkStripe(p,part,api,checkSpecial){const partial=project(p,part);const r=part.special?checkSpecial(partial):api.check(partial);
 if(r.leaves!==p.cuts.length+p.open.length||r.references!==partial.profiles.length)throw Error("stripe changed leaf or profile count");
 return {part,strict:r.strict,identity:r.identity,leaves:r.leaves,references:r.references,least:r.leastBlockLogLowerTrillionths};}
function reconcile(p,expected,receipts,width=64){
 const parts=shards(p,width);if(receipts.length!==parts.length)throw Error("missing stripe");
 let strict=0n,identity=0n,references=0,least=null;for(let i=0;i<parts.length;i++){const r=receipts[i];if(JSON.stringify(r.part)!==JSON.stringify(parts[i])||r.leaves!==p.cuts.length+p.open.length)throw Error("stripe identity");strict+=BigInt(r.strict);identity+=BigInt(r.identity);references+=r.references;if(r.least!==null){const h=BigInt(r.least);if(least===null||h<least)least=h;}}
 const fixed=p.fixedPrefix||[p.first];let mass=1n;for(let i=2;i<=p.n-1-fixed.length;i++)mass*=BigInt(i);
 const out={strict:String(strict),identity:String(identity),open:String(mass-strict-identity),references,leaves:p.cuts.length+p.open.length,leastBlockLogLowerTrillionths:least===null?null:String(least)};
 for(const k of Object.keys(out))if(out[k]!==expected[k])throw Error("aggregate mismatch: "+k);return out;
}
module.exports={shards,project,checkStripe,reconcile};