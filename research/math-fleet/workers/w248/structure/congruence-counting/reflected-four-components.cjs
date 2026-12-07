'use strict';
const {chart}=require('./reflected-repeated-triples.cjs');
const {reflected,evenReflected}=require('./reflected-odd-terminal.cjs');
const {chartKey}=require('./verify-reflected-terminal-through-55.cjs');
function invariantShapes(q,n){
 const boxes=(q%2?reflected:evenReflected)(q,n,{shapes:true}).shapes.filter(x=>x.size===n);
 return [...new Map(boxes.map(x=>[chartKey(x.A),x.A])).values()];
}
function hexagons(q,n,b,cross=false){
 const shapes=invariantShapes(q,n),six=invariantShapes(6,12);
 if(six.length!==1||q<=12+b||n+b>=2*q)throw Error('wrong margin');
 const {R,matrix,H,NH,put,nb,ref,translate,sig,places,syms,fits,marks,possSubset,countGcd}=chart(six[0],b);
 const disjoint=(a,v)=>!a.some(t=>v.includes(t));
 const pairs=places(H,H).filter(p=>disjoint(NH,p.N)),sym=syms(H),smallTriples=[],dedup=new Set();
 const stats={q,n,b,R,smallPairs:pairs.length,fixedPair:0,smallTriples:0,embedsPair:0,embedsTriple:0,nearLarge:0,nearFixed:0,reflectedPairs:0,largeBoth:0,fourth:0,fourBoth:0,maxTrace:0,maxImage:0};
 for(const p of pairs)for(const h of sym){
  const X=translate(h,p.X.map(ref));if(possSubset(X,p.X))stats.fixedPair++;
  const N=nb(X);if(!disjoint(N,NH)||!disjoint(N,p.N))continue;
  const key=[sig(p.X),sig(X)].sort().join('|');if(dedup.has(key))continue;dedup.add(key);smallTriples.push([...H,...p.X,...X]);
 }
 stats.smallTriples=smallTriples.length;
 function markTest(A,X,Y){const v={disjoint:0,rotation:0,both:0,maxTrace:0,maxCandidateProduct:0};marks(A,X,Y,v);
  stats.maxTrace=Math.max(stats.maxTrace,v.maxTrace);stats.maxImage=Math.max(stats.maxImage,v.maxCandidateProduct);return v.both;
 }
 const remote={both:0,translations:0,possible:0};
 for(const a of shapes){
  const A=a.map(x=>put(...x)),NA=nb(A),as=syms(A),used=new Set();
  for(const p of pairs)if(fits(A,[...NH,...p.N],b))stats.embedsPair++;
  for(const triple of smallTriples)if(fits(A,nb(triple),b)){
    stats.embedsTriple++;
    if(cross){
     const Y=triple.map(i=>matrix[i]),{selfMarks,crossPair}=require('./reflected-cross-embeddings.cjs'),{crossTranslations}=require('./reflected-cross-translations.cjs');
     const own=selfMarks(a,b),u=own.rot||own.trans||crossPair(a,Y,b).compatible,v=own.trans||crossTranslations(a,Y,b).twos;
     if(u)remote.both++;if(v)remote.translations++;if(u&&v)remote.possible++;
    }
  }
  const close=places(A,H).filter(p=>disjoint(NA,p.N));stats.nearLarge+=close.length;
  for(const p of close)for(const h of as){
   const X=translate(h,p.X.map(ref));if(possSubset(X,p.X))stats.nearFixed++;
   const N=nb(X);if(!disjoint(N,NA)||!disjoint(N,p.N))continue;
   const key=[sig(p.X),sig(X)].sort().join('|')+'#'+h;if(used.has(key))continue;used.add(key);stats.reflectedPairs++;
   const Y=[...NA,...p.N,...N];
   stats.largeBoth+=markTest(A,A,Y);
   for(const v of pairs){const E=translate(p.g,v.X),NE=nb(E);
    if(disjoint(NE,Y)&&possSubset(translate(h,E.map(ref)),E)){
     stats.fourth++;stats.fourBoth+=markTest(A,[...A,...p.X,...X,...E],[...Y,...NE]);
    }
   }
  }
 }
 if(stats.fixedPair||stats.embedsPair||(cross?remote.possible:stats.embedsTriple)||stats.nearFixed||stats.largeBoth||stats.fourBoth)throw Error('unresolved quadruple');
 return {...stats,gcdTests:countGcd(),...(cross?{remote}:{})};
}
if(require.main===module)console.log(JSON.stringify([[16,30,1],[16,31,0],[17,32,1]].map(args=>hexagons(...args))));
module.exports={invariantShapes,hexagons};
