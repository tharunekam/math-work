'use strict';
const {chart}=require('./reflected-repeated-triples.cjs');
const {invariantShapes,hexagons}=require('./reflected-four-components.cjs');
const {embeddings,selfMarks,crossPair}=require('./reflected-cross-embeddings.cjs');
const {crossTranslations}=require('./reflected-cross-translations.cjs');
function fixedTwoAndHexagons(q,n,j,m,b){
 const As=invariantShapes(q,n),Bs=invariantShapes(j,m),Hs=invariantShapes(6,12);
 if(Hs.length!==1||q<=12+b||n+b>=2*q)throw Error('shape margin');
 const C=chart(Hs[0],b),{H,NH,put,nb,translate,ref,syms,sig,places,fits,marks,possSubset}=C;
 const disjoint=(x,y)=>!x.some(a=>y.includes(a)),to=a=>a.map(x=>put(...x));
 const nearby=(a,v)=>places(a,v).filter(p=>disjoint(nb(a),p.N));
 const fixed=(a,p)=>syms(a).some(g=>possSubset(translate(g,p.X.map(ref)),p.X));
 const z={q,n,j,m,b,abChecks:0,abFixed:0,ahFixed:0,bhFixed:0,hhFixed:0,absorbB:0,absorbHH:0,absorbBHH:0,crossBoth:0,crossInverse:0,farPossible:0,closeAHH:0,closeBHH:0,largeBoth:0,bridges:0,allBoth:0,maxTrace:0,maxEntry:0};
 function both(A,X,Y){const t={maxTrace:0,maxCandidateProduct:0,disjoint:0,rotation:0,both:0};marks(A,X,Y,t);z.maxTrace=Math.max(z.maxTrace,t.maxTrace);z.maxEntry=Math.max(z.maxEntry,t.maxCandidateProduct);return t.both;}
 const hh=nearby(H,H);for(const p of hh)if(fixed(H,p))z.hhFixed++;
 function twins(A){const near=nearby(A,H),N=nb(A),rows=[],done=new Set();
  for(const p of near)for(const g of syms(A)){const X=translate(g,p.X.map(ref)),M=nb(X);if(!disjoint(M,N)||!disjoint(p.N,M))continue;
   const key=[sig(p.X),sig(X)].sort().join('|')+'#'+g;if(done.has(key))continue;done.add(key);rows.push({p,g,X,N:[...N,...p.N,...M]});}
  return {near,rows};}
 for(const B0 of Bs){const B=to(B0),tB=twins(B),hb=nearby(H,B);z.closeBHH+=tB.rows.length;z.bhFixed+=tB.near.filter(p=>fixed(B,p)).length;
 for(const A0 of As){const A=to(A0),tA=twins(A),ab=nearby(A,B);z.abChecks+=ab.length;z.abFixed+=ab.filter(p=>fixed(A,p)).length;
  z.ahFixed+=tA.near.filter(p=>fixed(A,p)).length;
  z.absorbB+=embeddings(A0,B0,b).length;
  for(const p of hh)if(fits(A,[...NH,...p.N],b))z.absorbHH++;
  for(const x of tB.rows)if(fits(A,x.N,b)){z.absorbBHH++;const Y=[...B,...x.p.X,...x.X].map(i=>C.matrix[i]),own=selfMarks(A0,b);
    const u=own.rot||own.trans||crossPair(A0,Y,b).compatible,v=own.trans||crossTranslations(A0,Y,b).twos;
    if(u)z.crossBoth++;if(v)z.crossInverse++;if(u&&v)z.farPossible++;
  }
  z.closeAHH+=tA.rows.length;for(const x of tA.rows){z.largeBoth+=both(A,A,x.N);
   for(const p of hb){const E=translate(x.p.g,p.X),NE=nb(E);if(!disjoint(NE,x.N)||!possSubset(translate(x.g,E.map(ref)),E))continue;
    z.bridges++;z.allBoth+=both(A,[...A,...x.p.X,...x.X,...E],[...x.N,...NE]);}
  }
 }}
 if(z.abFixed||z.ahFixed||z.bhFixed||z.hhFixed||z.absorbB||z.absorbHH||z.farPossible||z.largeBoth||z.allBoth)throw Error('unresolved four-component chart');
 return {...z,gcdTests:C.countGcd()};
}
function verify(){
 return {twoAndTwo:[[16,30,8,16,1],[16,31,8,16,0],[17,32,8,16,1],[24,44,1,4,1]].map(x=>fixedTwoAndHexagons(...x)),
 threeHexagons:[[18,34,1],[18,35,0],[19,36,1]].map(x=>hexagons(...x,true))};
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={fixedTwoAndHexagons,verify};
