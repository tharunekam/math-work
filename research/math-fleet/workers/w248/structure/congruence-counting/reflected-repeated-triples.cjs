'use strict';
const {embeddings,crossPair,selfMarks}=require('./reflected-cross-embeddings.cjs');
const {crossTranslations}=require('./reflected-cross-translations.cjs');
const {simultaneousMarks}=require('./simultaneous-integral-marks.cjs');
function chart(H0,b){
 const R=4+2*b,N0=1025;
 const matrix=[],ids=new Map(),height=[],invs=[],refs=[],stars=[];
 function put(a,b,c,d){
   if(a<0||!a&&(b<0||!b&&(c<0||!c&&d<0))){a=-a;b=-b;c=-c;d=-d;}
   const m=Math.max(Math.abs(a),Math.abs(b),Math.abs(c),Math.abs(d));if(m>=33554432)throw Error('matrix integer bound');
   const key=[a,b,c,d].join(',');if(!ids.has(key)){ids.set(key,matrix.length);matrix.push([a,b,c,d]);height.push(m);}return ids.get(key);
 }
 function mul(i,j){const [a,b,c,d]=matrix[i],[e,f,g,h]=matrix[j];return put(a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h);}
 function iv(i){const [a,b,c,d]=matrix[i];return invs[i]??(invs[i]=put(d,-b,-c,a));}
 function ref(i){const [a,b,c,d]=matrix[i];return refs[i]??(refs[i]=put(a,-b,-c,d));}
 const I=put(1,0,0,1),S=put(0,-1,1,0),T=put(1,1,0,1),V=iv(T),letters=[S,T,V],tr=i=>Math.abs(matrix[i][0]+matrix[i][3]);
 const star=i=>stars[i]??(stars[i]=[i,...letters.map(h=>mul(i,h))]),nb=A=>[...new Set(A.flatMap(star))],translate=(g,A)=>A.map(x=>mul(g,x));

 const H=H0.map(x=>put(...x)),NH=nb(H),J=H.map(ref),NJ=nb(J);
 const sw=[I],vis=new Set(sw),words=[];let wave=sw;
 for(let d=1;d<=R;d++){let next=[];for(let x of wave)for(let y of star(x))if(!vis.has(y)){vis.add(y);next.push(y);}wave=next;if(d>=3)words.push(...wave);}
 const sig=X=>X.slice().sort((a,b)=>a-b).join(','),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 function subset(A,B){const s=new Set(B);return A.every(v=>s.has(v));}
 let gcdTests=0;
 function possible(x,Y,S,H){if(S.has(x))return true;if(height[x]+H<N0)return false;
   for(let y of Y)for(let sign of [1,-1]){gcdTests++;let c=0;for(let j=0;j<4;j++){c=gcd(c,matrix[x][j]-sign*matrix[y][j]);if(c&&c<N0)break;}if(!c||c>=N0)return true;}return false;}
 function possSubset(A,B){const s=new Set(B),h=Math.max(...B.map(i=>height[i]));return A.every(x=>possible(x,B,s,h));}

 function places(A,B){let gs=new Set;const NB=nb(B);for(let x of A)for(let w of words){const y=mul(x,w);for(let z of B)gs.add(mul(y,iv(z)));}
   const out=new Map();for(let g of gs){const X=translate(g,B);out.set(sig(X),{g,X,N:translate(g,NB)});}return [...out.values()];}
 function fits(A,Y,bound){const set=new Set(Y),h=Math.max(...Y.map(i=>height[i]));
   for(let x of A.slice(0,bound+1))for(let y of Y){let g=mul(y,iv(x)),outside=0;for(let z of A)if(!possible(mul(g,z),Y,set,h)&&++outside>bound)break;if(outside<=bound)return true;}return false;}
 function marks(A,X,Y,stats){
   const Nset=new Set(Y),hi=Math.max(...Y.map(i=>height[i])),hs=new Set();
   for(let x of A.slice(0,b+1))for(let y of Y)hs.add(mul(y,iv(x)));
   let canS=false,canT=false;
   for(const g of hs){let t=tr(g);stats.maxTrace=Math.max(stats.maxTrace,t);const rot=!t||t>=N0,trans=g!==I&&(t===2||t+2>=N0);if(!rot&&!trans)continue;
     let ex=0;for(let x of X){let z=mul(g,x);stats.maxCandidateProduct=Math.max(stats.maxCandidateProduct,height[z]);if(!possible(z,Y,Nset,hi)&&++ex>b)break;}
     if(ex<=b){canS=canS||rot;canT=canT||trans;}
   }
   stats.disjoint++;if(canS)stats.rotation++;if(canS&&canT){stats.looseBoth=(stats.looseBoth||0)+1;
     const c=simultaneousMarks(A.map(i=>matrix[i]),X.map(i=>matrix[i]),Y.map(i=>matrix[i]),b);
     stats.jointPairs=(stats.jointPairs||0)+c.stats.candidatePairs;stats.jointModuli=(stats.jointModuli||0)+c.stats.modulusTests;
     if(c.survivors.length){stats.both++;(stats.jointExamples??=[]).push(c.survivors.slice(0,2));}
   }
 }


 const syms=A=>A.map(x=>mul(x,iv(ref(A[0])))).filter(g=>subset(translate(g,A.map(ref)),A));
 return {R,matrix,H,J,NH,NJ,put,nb,ref,translate,sig,places,syms,fits,marks,possSubset,countGcd:()=>gcdTests};
}
function exchangedSmallTriple(As,H0,n,b){
 const k=As[0].length,{R,matrix,H,J,NH,NJ,put,nb,ref,translate,sig,places,syms,fits,marks,countGcd}=chart(H0,b);
 const pairs=places(H,J).filter(p=>!p.N.some(x=>NH.includes(x)));
 const stats={R,individualFits:0,smallPairs:pairs.length,smallPairFits:0,farBothPossible:0,farTranslationsPossible:0,farCompatible:0,near:0,swapped:0,disjoint:0,rotation:0,both:0,maxTrace:0,maxCandidateProduct:0};
 for(let AA of As){const A=AA.map(x=>put(...x)),NA=nb(A);if(NA.length!==n)throw Error('large size');
  for(let target of [NH,NJ])if(fits(A,target,b))stats.individualFits++;
  for(let p of pairs)if(fits(A,[...NH,...p.N],b)){
   stats.smallPairFits++;
   const own=selfMarks(AA,b),Y=[...H,...p.X].map(i=>matrix[i]);
   if(own.rot||own.trans)throw Error('individual near-embedding needs a mixed-case test');
   const c=crossPair(AA,Y,b),t=crossTranslations(AA,Y,b);if(c.compatible)stats.farBothPossible++;
   if(t.twos)stats.farTranslationsPossible++;if(c.compatible&&t.twos)stats.farCompatible++;
  }
  const symmetries=syms(A);
  if(!symmetries.length)throw Error('missing large reflection');
  const close=places(A,H).filter(p=>!p.N.some(x=>NA.includes(x)));stats.near+=close.length;
  const done=new Set();for(let p of close)for(let h of symmetries){
    const X=translate(h,p.X.map(ref)),N=nb(X);if(N.some(x=>NA.includes(x)||p.N.includes(x)))continue;
    const tag=[sig(p.X),sig(X)].sort().join('|');if(done.has(tag))continue;done.add(tag);stats.swapped++;
    marks(A,[...A,...p.X,...X],[...NA,...p.N,...N],stats);
  }
 }
 return {k,n,b,...stats,gcdTests:countGcd()};
}

function repeatedLargeTriple(E0,H0,n,b,checkFixed=false){
 const k=H0.length,{R,matrix,H,J,put,nb,ref,translate,sig,places,syms,marks,possSubset,countGcd}=chart(H0,b);
 const stats={R,near:0,fixed:0,swapped:0,disjoint:0,rotation:0,both:0,maxTrace:0,maxCandidateProduct:0,isolatedFits:0};
 const E=E0.map(x=>put(...x)),NE=nb(E);if(NE.length!==n)throw Error('small size');
 const symmetries=syms(E);
 if(!symmetries.length)throw Error('missing small reflection');
 const done=new Set();for(const p of places(E,H)){
   if(p.N.some(x=>NE.includes(x)))continue;stats.near++;
   for(const h of symmetries){
    const X=translate(h,p.X.map(ref)),N=nb(X);
    if(checkFixed&&possSubset(X,p.X))stats.fixed++;
    if(N.some(y=>NE.includes(y)||p.N.includes(y)))continue;
    const key=[sig(p.X),sig(X)].sort().join('|');if(done.has(key))continue;done.add(key);
    stats.swapped++;const all=[...E,...p.X,...X];marks(all,all,[...NE,...p.N,...N],stats);
   }
 }
 for(const raw of [H,J])if(embeddings(raw.map(i=>matrix[i]),E0,b).length)stats.isolatedFits++;
 return {k,n,b,...stats,gcdTests:countGcd()};
}

module.exports={exchangedSmallTriple,repeatedLargeTriple,chart};
