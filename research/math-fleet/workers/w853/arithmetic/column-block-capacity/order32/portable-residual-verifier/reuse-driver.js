"use strict";
// The calling bundle pins every predecessor input and every imported proof.
function context(api,regularSources,closedPackets,oldInnerPackets,oldMissing,terminal37,shortCylinders,lowCounter,selector){
 const open=oldMissing.slice();for(const packet of oldInnerPackets)open.push(...packet.p.open);
 const closed=[[6,1],[1,3],[3,1],...closedPackets.map(row=>row.prefix),...terminal37.map(row=>row.prefix),...shortCylinders];
 const search=selector.unsettled(32,open,closed,lowCounter(32,184),184,4);
 if(api.energy.find(r=>r.n===32).finalThreshold!==186)throw Error("incorrect high-energy threshold");
 return {known:search.verdict,viableResidualPrefixes:search.viable,source:regularSources["prefix-search.js"]};
}
function propose(prefix,budget,referenceBanks,ctx,stock,fast,criterion,pricing,selector){
 if(!Number.isInteger(budget)||budget<1)throw Error("positive node budget required");
 const quick=criterion.kernel(fast,pricing,referenceBanks);
 const p=selector.generator(stock,fast,ctx.source,criterion,quick,ctx.known,prefix,budget);
 const r=selector.price(p,quick,ctx.known);
 return {n:32,prefix,budget,referenceInners:referenceBanks.map(x=>x.inner),p,r};
}
function original(packet,referenceBanks,ctx,stock,criterion,pricing,selector){
 if(packet.n!==32||JSON.stringify(packet.referenceInners)!==JSON.stringify(referenceBanks.map(x=>x.inner)))throw Error("reference identity");
 const result=selector.price(packet.p,criterion.kernel(stock,pricing,referenceBanks),ctx.known);
 if(JSON.stringify(result)!==JSON.stringify(packet.r))throw Error("original verifier discrepancy");
 return result;
}
module.exports={context,propose,original};