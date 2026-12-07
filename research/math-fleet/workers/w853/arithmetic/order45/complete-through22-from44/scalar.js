'use strict';
function calc(b,inputs,L,mode){
 const M=b.model(inputs),s=M.original(L);
 if(mode==='coarse'){const c=s.T.coarse(L);if(c[0][0]!==45||c[0][1]!==L||c[0][2]<=0)throw Error('coarse');return {n:45,L,mode,c};}
 if(mode==='primitive'){const p=s.T.priced(L,true,true,M.core.p.gram);if(p.n!==45||p.L!==L||p.failures.length)throw Error('primitive');return {n:45,L,mode,p};}
 const z=(mode==='conditional'?M.conditioned(L):s).M.direct(L,0,mode!=='direct');
 if(z.goal!=='1193565691963'||z.max!==727401||z.missing.length)throw Error('incomplete '+L);let at=0;for(const [lo,hi,price,,ok] of z.cells){if(!ok||lo!==at||hi<=lo||BigInt(price)*100000n<=1193565691963n)throw Error('cell');at=hi;}if(at!==727401)throw Error('endpoint');
 return {n:45,L,mode,z};
}
module.exports={calc};
