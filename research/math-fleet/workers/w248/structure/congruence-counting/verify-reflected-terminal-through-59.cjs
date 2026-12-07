'use strict';
const {fixedProfile}=require('./compact-terminal-profile.cjs');
const {reflected,evenReflected}=require('./reflected-odd-terminal.cjs');
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs');
const {nearScreen}=require('./verify-separated-paired-22.cjs');
const {partitions,spectrum,almostFits,chartKey}=require('./verify-reflected-terminal-through-55.cjs');
const {tripleCase}=require('./reflected-six-cycle-triples.cjs');
function verify(){
 const profile=fixedProfile(3,29,0).profile.map(x=>x[0]/2),cache=new Map(),out=[];
 function shapes(k,n){const key=[k,n].join();if(!cache.has(key)){
   const r=(k%2?reflected:evenReflected)(k,n,{shapes:true}).shapes.filter(z=>z.size===n);
   cache.set(key,[...new Map(r.map(x=>[chartKey(x.A),x.A])).values()]);}return cache.get(key);}
 const H=enumerateCandidates(6,false,{closedMin:12,closedMax:12,slack:1,shapesOnly:true}).owned;
 if(H.length!==1||shapes(6,12).length!==1)throw Error('six-cycle classes');
 for(let K of [28,29]){
   const connected=(K%2?reflected:evenReflected)(K),raw=partitions(K,profile),spec=spectrum(raw,profile,K,reflected,evenReflected),rows=[],mirror=[],triples=[];
   if(connected.stats.withBoth)throw Error('connected exception');
   for(const opt of spec.combos){
     const [q,h]=opt.parts,[n,m]=opt.sizes,b=opt.budget,hi=4+2*b;
     if(opt.parts.length===3){
       if(opt.parts[1]!==6||opt.parts[2]!==6||m!==12||opt.sizes[2]!==12||b>1)throw Error('unhandled triple');
       const v=tripleCase(shapes(q,n),shapes(6,12)[0],n,b);
       if(v.smallPairFits||v.shieldedBoth||v.both||n+b>=2*q)throw Error('triple survivor');
       triples.push(v);continue;
     }
     if(opt.parts.length!==2)throw Error('unhandled partition');
     if(q===h){
       if(q!==14||m!==27||n!==27||b!==1||shapes(q,n).length)throw Error('exchanged component');
       const aa=enumerateCandidates(q,false,{closedMin:n,closedMax:n,slack:n-2*q+1,shapesOnly:true}).owned;
       for(let A of aa){const B=A.map(([a,b,c,d])=>[a,-b,-c,d]),far=almostFits([A],[B],0,[1]);
         const r=nearScreen([A],[B],q,h,n,m,3,hi,[1]);if(far.fits||r.withBoth)throw Error('exchange survivor');
         mirror.push({far,...r});}continue;
     }
     const A=shapes(q,n),B=shapes(h,m),far=q>m+b?{pairs:0,fits:0}:almostFits(A,B,b),r=nearScreen(A,B,q,h,n,m,3,hi,[1],true);
     if(far.fits||r.withBoth||n+b>=2*q)throw Error('pair survivor');
     rows.push({q,n,h,m,b,hi,large:A.length,small:B.length,far,...r});
   }
   out.push({connected,raw,spec,rows,mirror,triples});
 }
 return out;
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={verify};
