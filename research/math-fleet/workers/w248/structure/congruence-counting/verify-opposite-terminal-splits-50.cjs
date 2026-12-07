'use strict';
const cat=require('./opposite-power-census-50-inventory.json'),frame=require('./opposite-cusp-50-euclidean-ledger.json');
const {powerCensus}=require('./verify-opposite-cusp-candidates.cjs'),{denseCongruenceClasses}=require('./positive-direction-integral-census.cjs');
const frames=require('./euclidean-translation-certificates.cjs'),signed=require('./verify-opposite-cusp-50-signed-buckets.cjs');
const small=[[40,48],[49,50],[51,52],[53,54],[55,56]],large=[[0,25],[25,27],[27,29],[29,30]];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function verify(replay=false){
 if(cat.L!==50||cat.minN!==1341||cat.powers.length!==1447||cat.powers.reduce((s,[n,r])=>s+r.length,0)!==418791)throw Error('radius-50 powers');
 if(replay&&(!eq(powerCensus(50,1341,denseCongruenceClasses),cat)||!eq(frames.census(cat).rows,frame.rows)))throw Error('first-stage replay');
 const queries=frame.rows.filter(r=>r.difficult.length).map(r=>({n:r.n,ks:r.difficult,L:Math.max(...r.difficult)+2})),high=queries.filter(q=>q.L>=57).sort((a,b)=>a.L-b.L||a.n-b.n);
 const byN=new Map(),counts={},checks=[];function add(z){for(const v of z.details){if(byN.has(v.n))throw Error('duplicate');byN.set(v.n,v);for(const row of v.rows)counts[row[1]]=(counts[row[1]]||0)+1;}}
 for(const [lo,hi] of small){const z=require('./opposite-cusp-50-signed-bounds-'+lo+'-'+hi+'.json');if(replay&&!eq(signed.bucket(frame,lo,hi),z))throw Error('signed bucket');add(z);}
 for(const [lo,hi] of large){const z=require('./opposite-cusp-50-large-signed-'+lo+'-'+hi+'.json');if(replay&&!eq(signed.solve(high.slice(lo,hi),z.mode),z))throw Error('upper signed bucket');add(z);}
 let total=0,volume=0,short=0,equal=0,left=0;
 for(const v of frame.rows){total+=v.candidates;volume+=v.volume;short+=v.short;equal+=v.equal;left+=v.difficult.length;
  if(v.candidates!==v.volume+v.short+v.equal+v.difficult.length)throw Error('coverage');
  const row=byN.get(v.n),xs=row?.rows||[];if(!eq(v.difficult,xs.map(x=>x[0])))throw Error('residual coverage');
  for(const x of xs){if(x[1]==='mixed'){if(x[2]>x[0])throw Error('mixed length');continue;}
   if(x[1]==='signed-diameter'){if(!Number.isInteger(x[4])||x[4]<=x[2]||x[4]>row.L+1)throw Error('truncated diameter');continue;}
   if(x[1]!=='terminal'&&x[1]!=='preceding')throw Error('unresolved case');
   const [k,,D,P,T]=x;checks.push([v.n,k,D,P,T,P+2*(T+2)]);
  }
 }
 if(!eq([total,volume,short,equal,left,queries.length,counts.mixed,counts['signed-diameter'],checks.length],[525464,7935,505029,4224,8276,1032,1165,7091,20]))throw Error('totals');
 const threshold=Math.min(...checks.map(x=>x[5]));if(threshold!==334)throw Error('threshold');return {total,volume,short,equal,left,counts,threshold,checks};
}
if(require.main===module)console.log(JSON.stringify(verify(process.argv.includes('--replay'))));module.exports={verify};
