'use strict';
function make(engine,P){const {api,mix,reference}=engine;
 function slice(row,lo,hi){const p=row.p,profiles=p.profiles.slice(lo,hi),cuts=[],open=p.open.slice();
  for(const c of p.cuts)if(Number.isInteger(c.index)&&c.index>=lo&&c.index<hi)cuts.push({...c,index:c.index-lo});else open.push(c.prefix);
  const r=api.check({...p,profiles,cuts,open});if(r.identity!=='0'||r.references!==hi-lo||r.leaves!==row.r.leaves)throw Error('slice identity or count');
  return {lo,hi,strict:r.strict,min:r.leastBlockLogLowerTrillionths};}
 function fixed(row){const {p,inner}=row,cuts=[],open=p.open.slice();for(const c of p.cuts)if(c.index===undefined)cuts.push(c);else open.push(c.prefix);
  const q={...p,profiles:[],cuts,open};const r=inner?mix.mixed(q,api,reference,P):api.check(q);return r;}
 function endpoints(row){const p=row.p,pending=new Set(p.open.map(k=>k.join(','))),stats=[];for(const e of row.ends||[]){if(e.prefix.length!==28||!pending.delete(e.prefix.join(',')))throw Error('orphan endpoint');const f=Array(29).fill(0);e.prefix.forEach((d,i)=>f[d]=i+1);
  const bound=api.get('./four-block-certificate').tangent(f,e.weights,e.groups,P);if(bound.status!=='bound'||bound.base[0]<=bound.base[1]||String(bound.base[0]*1000000000000n/bound.base[1]-1000000000000n)!==e.excessTrillionths)throw Error('endpoint ratio');stats.push(e.excessTrillionths);}return stats;}
 function join(row,base,parts,ends){let used=0,strict=0n,minimum=null;for(const q of parts.slice().sort((a,b)=>a.lo-b.lo)){if(q.lo!==used||q.lo>=q.hi)throw Error('noncontiguous');used=q.hi;strict+=BigInt(q.strict);if(q.min!=null&&(minimum===null||BigInt(q.min)<minimum))minimum=BigInt(q.min);}
 if(used!==row.p.profiles.length||ends.length!==(row.ends||[]).length)throw Error('incomplete profile or endpoint range');const result={...base,strict:String(BigInt(base.strict)+strict),open:String(BigInt(base.open)-strict),references:used,leastBlockLogLowerTrillionths:minimum===null?null:String(minimum)};
 if(JSON.stringify(result)!==JSON.stringify(row.r))throw Error('whole stock row differs');return result;}
 return {slice,fixed,endpoints,join};}
module.exports={make};