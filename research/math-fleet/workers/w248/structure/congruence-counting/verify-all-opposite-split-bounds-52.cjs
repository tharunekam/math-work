'use strict';
const first=[[1341,1500],[1501,1700],[1701,2000],[2001,2500],[2501,3200],[3201,5000]];
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function verify(replay=false){
 const counts={powers:0,pairs:0,volume:0,mixed:0,frameShort:0,frameEqual:0,remaining:0},pop=new Map(),status={mixed:0,diameter:0,population:0};
 function stage(queries,row,refinement=false){
  const {L,threshold}=row;if(replay&&!same(row,require('./opposite-terminal-population-sieve.cjs').sieve(queries,L,threshold)))throw Error('marked rank replay');
  if(!same(queries.map(r=>[r.n,r.ks]),row.details.map(r=>[r.n,r.rows.map(x=>x[0])])))throw Error('sieve coverage');
  const next=[],observed={mixed:0,diameter:0,population:0,undecided:0};
  for(const r of row.details){const left=[];for(const [k,tag,cert] of r.rows){
   observed[tag]++;
   if(tag==='mixed'){if(!Number.isInteger(cert)||cert>k||cert>L)throw Error('mixed length');}
   else{
    if(!Array.isArray(cert)||!cert.length||new Set(cert.map(o=>o[0])).size!==cert.length)throw Error('empty diameter list');
    for(const [D,t,a,b,c] of cert){
     if(D!==k+1&&D!==k+2)throw Error('wrong split diameter');
     if(t==='diameter'){if(!Number.isInteger(a)||b<=D||b>L+1||b>a+2)throw Error('signed witness');}
     else if(t==='population'||t==='undecided'){if(![a,b,c].every(Number.isInteger)||a<2||b<8||c<Math.max(a,b))throw Error('impossible bounds');
      if((a>threshold||b>=threshold||c>=2*threshold)!==(t==='population'))throw Error('threshold');
     }else throw Error('diameter alternative');
    }
    const type=cert.some(z=>z[1]==='undecided')?'undecided':cert.every(z=>z[1]==='diameter')?'diameter':'population';
    if(tag!==type)throw Error('mixed alternatives');
   }
   if(tag==='undecided')left.push(k);else if(!refinement){status[tag]++;if(tag==='population'){if(!pop.has(r.n))pop.set(r.n,[]);pop.get(r.n).push(k);}}
  }if(left.length)next.push({n:r.n,ks:left});}
  if(!same(next,row.next)||!same(observed,row.counts))throw Error('sieve counts');return next;
 }
 let pending=[];
 for(const [lo,hi] of first){
  const r=require('./opposite-52-frame-'+lo+'-'+hi+'.json');
  if(r.L!==52||r.lo!==lo||r.hi!==hi||r.minN!==1341||r.scan.rowHeight!==2084||r.scan.K!==26||hi===5000&&hi<2*r.scan.rowHeight)throw Error('frame range');
  if(replay){const f=require('./opposite-cusps-52-first-stage.cjs');if(!same(r,f.certify(f.collect(52,1341,lo,hi))))throw Error('frame replay');}
  for(const a of r.rows){if(a.n<lo||a.n>hi||a.candidates!==a.volume+a.exactShortOrEqual+a.short+a.equal+a.difficult.length)throw Error('frame row');}
  for(const k in counts)counts[k]+=r[k];
  const qs=r.rows.filter(v=>v.difficult.length).map(v=>({n:v.n,ks:v.difficult}));pending.push(...stage(qs,require('./opposite-52-population-at-52-'+lo+'.json')));
 }
 for(const L of [54,56])pending=stage(pending,require('./opposite-52-population-at-'+L+'.json'));
 if(pending.length||counts.pairs!==counts.volume+counts.mixed+counts.frameShort+counts.frameEqual+counts.remaining||counts.remaining!==Object.values(status).reduce((a,b)=>a+b,0))throw Error('unresolved first census');
 const exact=require('./opposite-52-exact-signed-circle-candidates.json'),qs=[...pop].sort((a,b)=>a[0]-b[0]).map(([n,ks])=>({n,ks:ks.sort((a,b)=>a-b)}));stage(qs,exact,true);
 if(exact.L!==56||exact.counts.population||qs.some(r=>Math.max(...r.ks)+2>56))throw Error('circle not exact');
 const gap=require('./opposite-gap-pairs-through-52.json');
 if(replay&&!same(gap,require('./verify-opposite-gap-pairs-52.cjs').gapPairs(exact)))throw Error('pair replay');
 if(!same(exact.next.map(r=>[r.n,r.ks]),gap.rows.map(r=>[r.n,r.splits])))throw Error('gap coverage');
 const eligible=[];for(const g of gap.rows){
  const r=exact.details.find(v=>v.n===g.n);for(const k of g.splits){const u=r.rows.find(x=>x[0]===k)[2].filter(o=>o[1]==='undecided');
   if(u.length!==1||!same([u[0][0],u[0][2],u[0][3],u[0][4]],[g.D,g.circleTerminal,g.precedingBound,g.tailBound]))throw Error('exact signed populations');}
  const exp=[];for(const i of g.splits)for(const j of g.splits)if(i<=j)exp.push([i,j]);
  if(!same(exp,g.pairs.map(v=>v.slice(0,2))))throw Error('missing opposite pair');
  if(g.pairs.some(x=>x[2]<=52))eligible.push(g);
 }
 const b=require('./complete-original-signed-spectrum-1822.json');
 if(eligible.length!==37||eligible.some(r=>r.n!==1822&&r.precedingBound<348)||b.signed.at(-2)!==348||b.signed.at(-1)!==20||b.translation_distances[102]!==50||b.rotated_translation_distances[51]+1!==53)throw Error('sharp lower bound');
 return {radius:52,height:2084,counts,status,exactCandidates:exact.counts.undecided,exactLevels:exact.next.length,gapLevels:eligible.length,minimumPreceding:348,attainedAt:1822};
}
if(require.main===module)console.log(JSON.stringify(verify(process.argv.includes('--replay'))));module.exports={verify};
