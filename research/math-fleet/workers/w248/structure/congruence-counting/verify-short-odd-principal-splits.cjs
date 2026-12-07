'use strict';
const {smallK}=require('./verify-principal-and-cusp-through-50.cjs');
const {frame,check}=require('./euclidean-translation-certificates.cjs');
const {sieve}=require('./opposite-terminal-population-sieve.cjs');
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function verify(replay=false){
 const actual=require('./all-signed-principal-systoles-through-58.json').classes.filter(z=>z.n%2===1&&z.length<=55).map(z=>[z.n,z.length]).sort((a,b)=>a[0]-b[0]);
 const frames=require('./short-odd-principal-split-frames.json');
 if(!equal(actual,frames.map(r=>[r.n,r.length]))||actual.length!==226)throw Error('odd principal classes');
 const profile={},all=[];
 for(const {n,length,best,ks} of frames){const w=frame(n,best.z,best.x);if(!w)throw Error('missing frame');
  const e=(w.b%n+n)%n,b=Math.min(e,n-e);
  if(b<w.cost||b!==best.absoluteResidue||best.cutoff!==Math.ceil((b+w.cost)/2)||best.frameCost!==w.cost||best.cost>best.cutoff)throw Error('mixed threshold');
  check(n,best.sign*best.cutoff,best.z,best.x,best.tail,best.cost);
  const y=[];for(let k=0;k<best.cutoff;k++)if(!smallK(n,k).diameterTooLarge)y.push(k);
  if(!equal(y,ks))throw Error('translation exponent interval');
  profile[length]=(profile[length]||0)+1;all.push({n,ks});
 }
 let next=all,universal=Infinity;const stages=[];
 for(const L of [50,52,54]){
  const ledger=require('./short-odd-principal-split-sieve-'+L+'.json');
  if(ledger.L!==L||ledger.threshold!==256||!equal(ledger.details.map(z=>({n:z.n,ks:z.rows.map(r=>r[0])})),next))throw Error('unaccounted candidates');
  if(replay&&!equal(ledger,sieve(next,L,256)))throw Error('integral midpoint replay '+L);
  next=[];const counts={mixed:0,diameter:0,population:0,undecided:0};
  for(const z of ledger.details){const ks=[];for(const [k,tag,opts] of z.rows){counts[tag]++;
   if(tag==='mixed'){if(opts>k)throw Error('mixed word too long');continue;}
   if(!Array.isArray(opts)||!opts.length||opts.some(v=>v[0]!==k+1&&v[0]!==k+2))throw Error('diameter options');
   if(tag==='undecided'){ks.push(k);continue;}
   for(const o of opts){
    if(o[1]==='diameter'){if(o[3]<=o[0])throw Error('diameter witness');continue;}
    if(tag!=='population'||o[1]!=='population')throw Error('insufficient terminal bound');
    universal=Math.min(universal,Math.max(o[2]-1,o[3],Math.floor(o[4]/2)));
   }
  }if(ks.length)next.push({n:z.n,ks});}
  if(!equal(counts,ledger.counts)||!equal(next,ledger.next))throw Error('stage coverage');stages.push({L,counts});
 }
 const exponents=all.reduce((n,z)=>n+z.ks.length,0);
 if(next.length||universal!==307||exponents!==2588)throw Error('final bound');
 return {levels:actual.length,profile,exponents,stages,terminalAtMost:universal};
}
if(require.main===module)console.log(JSON.stringify(verify(process.argv.includes('--replay'))));
module.exports={verify};
