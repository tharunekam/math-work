'use strict';
const {fixedProfile}=require('./compact-terminal-profile.cjs');
const {reflected,evenReflected}=require('./reflected-odd-terminal.cjs');
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs');
const {nearScreen}=require('./verify-separated-paired-22.cjs');
const {partitions,spectrum,chartKey}=require('./verify-reflected-terminal-through-55.cjs');
const {tripleCase}=require('./reflected-six-cycle-triples.cjs');
const {embeddings,crossPair,selfMarks}=require('./reflected-cross-embeddings.cjs');
const {crossTranslations}=require('./reflected-cross-translations.cjs');
const {exchangedSmallTriple,repeatedLargeTriple}=require('./reflected-repeated-triples.cjs');
const {distinctTriple}=require('./reflected-distinct-triples.cjs');
function pairCase(opt,exchange,shapes,allShapes){
 const [q,h]=opt.parts,[n,m]=opt.sizes,b=opt.budget,hi=4+2*b;
 const A=exchange?allShapes(q,n):shapes(q,n),B=exchange?[]:shapes(h,m);
 let near={arrangements:0,disjoint:0,reflectionFixed:0,withRot:0,withBoth:0,compatible:0,maxTrace:0,gcd:0},far={shapePairs:0,largeLocalCannot:0,translationCannot:0,smLocalCannot:0,bothCrossCannot:0,unresolved:0},holes=[];
 function add(r){for(const k in near)if(k==='maxTrace')near[k]=Math.max(near[k],r[k]||0);else near[k]+=(r[k]||0);}
 
 function cannotT(a,v,t){if(selfMarks(a,t).trans)return false;return crossTranslations(a,v,t).twos===0;}
 for(const a of A){const partners=exchange?[a.map(([w,x,y,z])=>[w,-x,-y,z])]:B;
  for(const v of partners){
   far.shapePairs++;
   if(n+b<2*q&&(q>m+b||!embeddings(a,v,b).length)){far.largeLocalCannot++;continue;}
   {
    if(cannotT(a,v,b)||cannotT(v,a,b)){far.translationCannot++;continue;}
    if(m+b<2*h&&(h>n+b||!embeddings(v,a,b).length)){far.smLocalCannot++;continue;}
    const z=selfMarks(a,b);if(!z.rot&&!z.trans&&!crossPair(a,v,b).compatible){far.bothCrossCannot++;continue;}
   }
   far.unresolved++;if(holes.length<10)holes.push([A.indexOf(a),partners.indexOf(v)]);
  }
  if(exchange)add(nearScreen([a],partners,q,h,n,m,3,hi,[1]));
 }
 if(!exchange)add(nearScreen(A,B,q,h,n,m,3,hi,[1],true));
 return {q,h,n,m,b,exchange,large:A.length,small:B.length,far,near,holes};
}

function verify(){
 const profile=fixedProfile(3,33,0).profile.map(x=>x[0]/2),cache=new Map(),out=[];
 function shapes(k,n){const key=[k,n].join();if(!cache.has(key)){
   const r=(k%2?reflected:evenReflected)(k,n,{shapes:true}).shapes.filter(z=>z.size===n);
   cache.set(key,[...new Map(r.map(x=>[chartKey(x.A),x.A])).values()]);}return cache.get(key);}

 function allShapes(k,n){return enumerateCandidates(k,false,{closedMin:n,closedMax:n,slack:n-2*k+1,shapesOnly:true}).owned;}
 for(const K of [32,33]){
  const connected=(K%2?reflected:evenReflected)(K);
  if(connected.stats.withBoth)throw Error('connected exception');
  const raw=partitions(K,profile),spec=spectrum(raw,profile,K,reflected,evenReflected),pairs=[],triples=[];
  for(const z of spec.combos){
   const [q,h,j]=z.parts,[n,m,l]=z.sizes,b=z.budget;
   if(z.parts.length===2){
    for(const exchange of q===h&&n===m?[false,true]:[false]){
     const r=pairCase(z,exchange,shapes,allShapes);
     if(r.far.unresolved||r.near.withBoth)throw Error('two components survive');
     pairs.push(r);
    }continue;
   }
   if(z.parts.length!==3||b>1)throw Error('unhandled multiplicity');
   const tags=new Set(z.parts.map((k,i)=>[k,z.sizes[i]].join()));
   if(tags.size===3){
    const r=distinctTriple(shapes(q,n),shapes(h,m),shapes(j,l),n,b);
    if(n+b>=2*q||r.isolatedSmallFits||r.isolatedNearbySmallFits||r.shieldedBoth||r.both)throw Error('three fixed components survive');
    triples.push({kind:'distinct',...z,result:r});continue;
   }
   if(h===j&&m===l&&q>h){
    const A=shapes(q,n),B=shapes(h,m);if(n+b>=2*q||B.length!==1)throw Error('large versus two smalls');
    if(h===6){
     const r=tripleCase(A,B[0],n,b);
     if(q<=m+b||r.smallPairFits||r.shieldedBoth||r.both)throw Error('two hexagons survive');
     triples.push({kind:'hexagons',...z,result:r});
    }else{
     const fixed=distinctTriple(A,B,B,n,b),swapped=allShapes(h,m).map(y=>exchangedSmallTriple(A,y,n,b));
     if(fixed.pairFixed||fixed.isolatedSmallFits||swapped.some(v=>v.individualFits||v.farCompatible||v.both))throw Error('two small partners survive');
     triples.push({kind:'repeated-small',...z,fixed,swapped});
    }continue;
   }
   if(q===h&&n===m&&j<q){
    if(!((q===13&&n===25&&j===6&&l===12)||(q===16&&n===30&&j===1&&l===4))||b!==1||2*n+b>=4*q)throw Error('unhandled repeated large components');
    const E=shapes(j,l);if(E.length!==1)throw Error('single small shape');
    const keys=new Set(shapes(q,n).map(chartKey)),all=allShapes(q,n);
    if(all.filter(a=>keys.has(chartKey(a))).length!==keys.size)throw Error('independent invariant shapes');
    const records=all.map(a=>repeatedLargeTriple(E[0],a,l,b,keys.has(chartKey(a))));
    if(records.some(x=>x.fixed||x.isolatedFits||x.both))throw Error('isolated small component');
    triples.push({kind:'repeated-large',...z,records});continue;
   }
   throw Error('unhandled triple');
  }
  out.push({connected,raw,spec,pairs,triples});
 }
 return out;
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={verify};
