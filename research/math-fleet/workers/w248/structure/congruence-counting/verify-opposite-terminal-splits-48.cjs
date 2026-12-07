'use strict';
const candidate=require('./verify-opposite-cusp-candidates.cjs'),cyclic=require('./simultaneous-cyclic-diameters.cjs'),signed=require('./signed-cyclic-diameter-test.cjs'),{cyclicDistances}=require('./verify-opposite-splits-through-46.cjs');
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function verify(replay=false){const a=require('./opposite-cusp-48-candidate-ledger.json').rows,p=require('./opposite-cusp-48-lower-exact-distances.json'),q=require('./opposite-cusp-48-upper-exact-distances.json').simultaneous,b=require('./opposite-cusp-48-remaining-signed-distances.json');
 if(replay){if(!eq(candidate.verify(48).rows,a)||!eq(cyclic.solve(a.slice(0,250).filter(x=>x.difficult.length)),p)||!eq(cyclic.solve(a.slice(250).filter(x=>x.difficult.length)),q))throw Error('candidate replay');
 const qs=[...p.survivors,...q.survivors].map(([n,k])=>({n,difficult:[k]}));if(!eq(signed.solve(qs),b))throw Error('signed replay');}
 const all=[...p.detailed,...q.detailed],byN=new Map(all.map(r=>[r.n,r.rows])),counts={volume:0,short:0,mixed:0,diameter:0,unresolved:0};
 for(const r of a){const ls=byN.get(r.n)||[];if(!eq(r.difficult,ls.map(v=>v[0]))||r.candidates!==r.volume+r.short+r.difficult.length)throw Error('missing candidate');counts.volume+=r.volume;counts.short+=r.short;for(const l of ls)counts[l[1]]++;}
 const hard=all.flatMap(r=>r.rows.filter(v=>v[1]==='unresolved').map(v=>[r.n,v[0]])),late=b.detailed.flatMap(r=>r.rows.map(v=>[r.n,v[0]]));
 if(!eq(hard,late)||!eq(b.survivors,[[1511,49]])||!eq(Object.values(counts),[2243,121747,529,1876,22]))throw Error('residual');
 const n=1511,t=cyclicDistances(n,51),rows=[],hist=[];for(let e=0;e<n;e++){const k=Math.min(e,n-e),m=t.mixed[k],u=Math.min(k,m),v=Math.min(k+2,m);
 if(v>51)throw Error('unresolved circle');rows.push([e,u,v]);for(const h of [u,v])hist[h]=(hist[h]||0)+1;}
 if(hist[50]!==822||hist[51]!==58||t.mixed[49]!==51||t.mixed[98]!==48)throw Error('exceptional signed circle');
 return {counts,signedEliminated:21,remaining:b.survivors,n,rows,hist};
}
if(require.main===module)console.log(JSON.stringify(verify(process.argv.includes('--replay'))));module.exports={verify};
