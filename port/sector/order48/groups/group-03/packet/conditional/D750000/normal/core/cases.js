'use strict';
function certify(base,inputs,L){
 const model=base.model(inputs);
 if(L<=18){const r=model.original(L).T.coarse(L);if(r.length!==1||r[0][0]!==48||r[0][1]!==L||r[0][2]<=0)throw Error('coarse margin');return {n:48,L,method:'coarse',r};}
 if(L<=24){const r=model.original(L).T.priced(L,false,false,inputs.p.gram);if(r.n!==48||r.L!==L||r.failures.length)throw Error('priced local');return {n:48,L,method:'primitive',r};}
 if(L===26){const r=model.conditioned(L).T.priced(L,true,true,inputs.p.gram);if(r.n!==48||r.L!==L||r.failures.length)throw Error('conditioned local');return {n:48,L,method:'conditioned',r};}
 const r=model.original(L).M.direct(L,0,false),U=1193386972819n;let at=0,floor=Infinity;
 if(r.n!==48||r.L!==L||r.goal!==String(U)||r.loRaw!==0||r.max!==682089)throw Error('direct scope');
 for(const [a,b,c,,pass] of r.cells){if(a!==at||b<=a||(BigInt(c)*100000n>U)!==pass)throw Error('variance coverage');at=b;floor=Math.min(floor,c);}
 if(at!==r.max||floor!==r.lower||r.missing.length||BigInt(floor)*100000n<=U)throw Error('unsettled direct case '+L);
 return {n:48,L,method:'direct',r};
}
module.exports={certify};
