'use strict';
const {evenReflected,reflected}=require('./reflected-odd-terminal.cjs');
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs');
const {chartKey}=require('./verify-reflected-terminal-through-55.cjs');
const {distinctTriple}=require('./reflected-distinct-triples.cjs');
const {tripleCase}=require('./reflected-six-cycle-triples.cjs');
const {chart,exchangedSmallTriple,repeatedLargeTriple}=require('./reflected-repeated-triples.cjs');
const {embeddings,selfMarks,crossPair}=require('./reflected-cross-embeddings.cjs');
const {crossTranslations}=require('./reflected-cross-translations.cjs');
const shapesCache=new Map();function shapes(k,n){const key=[k,n].join();if(!shapesCache.has(key)){const z=(k%2?reflected:evenReflected)(k,n,{shapes:true}).shapes.filter(x=>x.size===n);shapesCache.set(key,[...new Map(z.map(x=>[chartKey(x.A),x.A])).values()]);}return shapesCache.get(key);}
function allShapes(k,n){return enumerateCandidates(k,false,{closedMin:n,closedMax:n,slack:n-2*k+1,shapesOnly:true}).owned;}

function closeFixed(large,small,b,remote=[]){
 let placesChecked=0,fixed=0,remoteChecks=0,remoteEmbeds=0,remotePass=0;
 for(const e of small){const C=chart(e,b);for(const a of large){
   const A=a.map(x=>C.put(...x)),N=new Set(C.nb(A)),syms=C.syms(A);
   for(const p of C.places(A,C.H)){if(p.N.some(x=>N.has(x)))continue;placesChecked++;
     if(!syms.some(g=>C.possSubset(C.translate(g,p.X.map(C.ref)),p.X)))continue;
     fixed++;
     const Y=[...a,...p.X.map(i=>C.matrix[i])];
     for(const v of remote){remoteChecks++;if(embeddings(v,Y,b).length)remoteEmbeds++;
       if(selfMarks(v,b).trans||crossTranslations(v,Y,b).twos)remotePass++;}
   }
 }}
 return {placesChecked,fixed,remoteChecks,remoteEmbeds,remotePass};
}
function attachment(near,small,remote,b){
 const z={disjoint:0,fixed:0,remoteCases:0,embeddings:0,eitherLocal:0,relativeOne:0,relativeTwo:0,unresolved:[]};
 for(const w of small){const c=chart(w,b);for(const a of near){const A=a.map(x=>c.put(...x)),S=new Set(c.nb(A)),sym=c.syms(A);
  for(const p of c.places(A,c.H)){if(p.N.some(y=>S.has(y)))continue;z.disjoint++;
   if(!sym.some(g=>c.possSubset(c.translate(g,p.X.map(c.ref)),p.X)))continue;z.fixed++;
   const pair=[...a,...p.X.map(i=>c.matrix[i])];
   for(const x of remote){z.remoteCases++;if(!embeddings(x,pair,b).length)continue;z.embeddings++;
    const own=selfMarks(x,b),u=own.rot||own.trans||crossPair(x,pair,b).compatible,v=own.trans||crossTranslations(x,pair,b).twos;
    if(own.rot||own.trans)z.eitherLocal++;if(u)z.relativeOne++;if(v)z.relativeTwo++;if(u&&v)z.unresolved.push([remote.indexOf(x),pair]);}
  }
 }}return z;
}
function verifyTriples(inv){const K=inv.spec.K;if(K<34||K>37)throw Error('unsupported rank');
 const rows=[];for(const z of inv.spec.combos.filter(x=>x.parts.length===3)){
 const [q,h,j]=z.parts,[n,m,l]=z.sizes,b=z.budget;
 if(b>1&&!(K===36&&q===24&&h===6&&j===6&&n===44&&m===12&&l===12&&b===3))throw Error('unexpected budget');
 const A=shapes(q,n),B=shapes(h,m),E=shapes(j,l);
 const tags=new Set(z.parts.map((k,i)=>[k,z.sizes[i]].join()));
 if(tags.size===3){
   const r=distinctTriple(A,B,E,n,b);
   if(n+b>=2*q||r.shieldedBoth||r.both)throw Error('distinct geometry');
   let deletion=null;
   if(r.isolatedSmallFits||r.isolatedNearbySmallFits){
     if(l+b>=Math.min(q,h)||n+m+b>=2*(q+h))throw Error('no deletion margin');
     const ae=closeFixed(A,E,b),be=closeFixed(B,E,b);
     if(ae.fixed||be.fixed){
       if(m+b>=2*h)throw Error('remote source capacity');
       const nearA=attachment(A,E,B,b),nearB=attachment(B,E,A,b);
       if(nearA.unresolved.length||nearB.unresolved.length)throw Error('single close attachment survives');
       deletion={ae,be,remaining:q+h,nearA,nearB};
     }else deletion={ae,be,remaining:q+h};
   }
   rows.push({kind:'distinct',...z,result:r,deletion});continue;
 }
 if(q>h&&h===j&&m===l){
   if(n+b>=2*q)throw Error('large standalone budget');
   if(h===6&&m===12){
     if(B.length!==1||q<=m+b)throw Error('hexagon margin');const r=tripleCase(A,B[0],n,b);
     if(r.smallPairFits||r.shieldedBoth||r.both)throw Error('two hexagons');
     rows.push({kind:'two-hexagons',...z,result:r});
   }else{
     const fixed=B.length?distinctTriple(A,B,B,n,b):null;
     const swapped=allShapes(h,m).map(y=>exchangedSmallTriple(A,y,n,b));
     if((fixed&&(fixed.isolatedSmallFits||fixed.isolatedNearbySmallFits||fixed.shieldedBoth||fixed.both))||swapped.some(v=>v.individualFits||v.farCompatible||v.both))throw Error('two identical smalls');
     rows.push({kind:'repeated-small',...z,fixed,swapped});
   }continue;
 }
 if(q===h&&n===m&&j<q){
   if(2*n+b>=4*q)throw Error('remaining pair budget');
   const keys=new Set(A.map(chartKey)),all=allShapes(q,n);
   if(all.filter(a=>keys.has(chartKey(a))).length!==keys.size)throw Error('invariant shape census');
   const records=E.flatMap(e=>all.map(a=>repeatedLargeTriple(e,a,l,b,keys.has(chartKey(a)))));
   if(records.some(r=>r.isolatedFits||r.both))throw Error('repeated large');
   let extra=null;
   if(records.some(r=>r.fixed)){
     const full=distinctTriple(A,A,E,n,b),close=closeFixed(A,E,b,A);
     if(full.both||full.shieldedBoth||close.remotePass)throw Error('close small and remote large');
     extra={full,close};
   }
   rows.push({kind:'repeated-large',...z,records,extra,remaining:2*q});continue;
 }
 throw Error('uncovered triple');
 }return {K,rows};
}
if(require.main===module){const K=Number(process.argv[2]);console.log(JSON.stringify(verifyTriples(require(K===36?'./reflected-disconnected-inventory-36.json':'./reflected-inventory-'+K+'.json'))));}
module.exports={verifyTriples,closeFixed};
