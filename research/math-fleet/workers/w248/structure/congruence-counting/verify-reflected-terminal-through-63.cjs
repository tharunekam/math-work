'use strict';
const {fixedProfile}=require('./compact-terminal-profile.cjs');
const {reflected,evenReflected}=require('./reflected-odd-terminal.cjs');
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs');
const {nearScreen}=require('./verify-separated-paired-22.cjs');
const {partitions,spectrum,almostFits,chartKey}=require('./verify-reflected-terminal-through-55.cjs');
const {tripleCase}=require('./reflected-six-cycle-triples.cjs');
const {embeddings,crossPair,selfMarks}=require('./reflected-cross-embeddings.cjs');
const {distinctTriple}=require('./reflected-distinct-triples.cjs');
function verify(){
 const profile=fixedProfile(3,31,0).profile.map(x=>x[0]/2),cache=new Map(),out=[];
 function shapes(k,n){const key=[k,n].join();if(!cache.has(key)){
   const r=(k%2?reflected:evenReflected)(k,n,{shapes:true}).shapes.filter(z=>z.size===n);
   cache.set(key,[...new Map(r.map(x=>[chartKey(x.A),x.A])).values()]);}return cache.get(key);}
 for(const K of [30,31]){
   const connected=(K%2?reflected:evenReflected)(K),raw=partitions(K,profile),spec=spectrum(raw,profile,K,reflected,evenReflected),rows=[],mirror=[],triples=[];
   if(connected.stats.withBoth)throw Error('connected exception');
   for(const opt of spec.combos){
     const [q,h,j]=opt.parts,[n,m,l]=opt.sizes,b=opt.budget,hi=4+2*b;
     if(n+b>=2*q && q!==h)throw Error('insufficient local margin');
     if(j!==undefined){
       if(opt.parts.length!==3||b>1)throw Error('unhandled triple');
       const A=shapes(q,n),B=shapes(h,m);
       if(h===j){
         if(h!==6||m!==12||l!==12||B.length!==1)throw Error('unhandled repeated component');
         const t=tripleCase(A,B[0],n,b);
         if(t.smallPairFits||t.shieldedBoth||t.both)throw Error('hexagon triple survivor');
         triples.push(t);
       }else{
         if(q<=h||h<=j)throw Error('unhandled multiplicity');
         const t=distinctTriple(A,B,shapes(j,l),n,b);
         if(t.pairFixed||t.isolatedSmallFits)throw Error('distinct triple survivor');
         triples.push({parts:opt.parts,sizes:opt.sizes,...t});
       }
       continue;
     }
     if(q===h){
       if(q!==15||m!==29||n!==29||b!==1||shapes(q,n).length)throw Error('exchanged component');
       const all=enumerateCandidates(q,false,{closedMin:n,closedMax:n,slack:n-2*q+1,shapesOnly:true}).owned;
       for(const A of all){
         const B=A.map(([a,b,c,d])=>[a,-b,-c,d]),cross=embeddings(A,B,0).length;
         const r=nearScreen([A],[B],q,h,n,m,3,hi,[1]);
         if(cross>1||r.withBoth)throw Error('two exchanged components survive');
         mirror.push({cross,...r});
       }continue;
     }
     const A=shapes(q,n),B=shapes(h,m),far=q>m+b?{pairs:0,fits:0}:almostFits(A,B,b);
     let cross=null;
     if(far.fits){
       cross={tested:0,embeddings:0,pairs:0,maxTrace:0};
       for(const a of A){
         const own=selfMarks(a,b);if(own.rot||own.trans)throw Error('self mark survives');
         for(const v of B){const c=crossPair(a,v,b);cross.tested++;cross.embeddings+=c.embeddings;cross.pairs+=c.compatible;cross.maxTrace=Math.max(cross.maxTrace,c.maxTrace);}
       }
       if(cross.pairs)throw Error('two compatible cross marks survive');
     }
     const r=nearScreen(A,B,q,h,n,m,3,hi,[1],true);
     if(r.withBoth)throw Error('close pair survives');
     rows.push({q,n,h,m,b,hi,large:A.length,small:B.length,far,cross,...r});
   }
   out.push({connected,raw,spec,rows,mirror,triples});
 }
 return out;
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={verify};
