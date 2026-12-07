'use strict';
function tripleCase(As,H0,n,b){
 const k=As[0].length,h=H0.length,R=4+2*b,N0=1025;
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
 const H=H0.map(x=>put(...x)),NH=nb(H);if(NH.length!==12)throw Error('six-cycle neighborhood');
 const sw=[I],vis=new Set(sw),words=[];let wave=sw;
 for(let d=1;d<=R;d++){let next=[];for(let x of wave)for(let y of star(x))if(!vis.has(y)){vis.add(y);next.push(y);}wave=next;if(d>=3)words.push(...wave);}
 const sig=X=>X.slice().sort((a,b)=>a-b).join(','),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 function subset(A,B){const s=new Set(B);return A.every(v=>s.has(v));}
 let gcdTests=0;
 function possible(x,Y,S,H){if(S.has(x))return true;if(height[x]+H<N0)return false;
   for(let y of Y)for(let sign of [1,-1]){gcdTests++;let c=0;for(let j=0;j<4;j++){c=gcd(c,matrix[x][j]-sign*matrix[y][j]);if(c&&c<N0)break;}if(!c||c>=N0)return true;}return false;}
 function possSubset(A,B){const s=new Set(B),h=Math.max(...B.map(i=>height[i]));return A.every(x=>possible(x,B,s,h));}
 function places(A){let gs=new Set;for(let x of A)for(let w of words){const y=mul(x,w);for(let z of H)gs.add(mul(y,iv(z)));}
   let out=new Map;for(let g of gs){const X=translate(g,H);out.set(sig(X),{g,X,N:translate(g,NH)});}return [...out.values()];}
 const HH=places(H).filter(o=>!o.N.some(x=>NH.includes(x)));
 const stats={R,smallRelative:HH.length,smallPairFits:0,shieldedPairs:0,shieldedBoth:0,nearA:0,swapped:0,fixedFirst:0,fixedTriple:0,disjoint:0,rotation:0,both:0,maxTrace:0,maxCandidateProduct:0};
 function fits(A,Y,bound){const set=new Set(Y),h=Math.max(...Y.map(i=>height[i]));
   for(let x of A.slice(0,bound+1))for(let y of Y){let g=mul(y,iv(x)),outside=0;for(let z of A)if(!possible(mul(g,z),Y,set,h)&&++outside>bound)break;if(outside<=bound)return true;}return false;}
 function marks(A,X,Y,shield=false){
   const Nset=new Set(Y),hi=Math.max(...Y.map(i=>height[i])),hs=new Set();
   for(let x of A.slice(0,b+1))for(let y of Y)hs.add(mul(y,iv(x)));
   let canS=false,canT=false;
   for(const g of hs){let t=tr(g);stats.maxTrace=Math.max(stats.maxTrace,t);const rot=!t||t>=N0,trans=g!==I&&(t===2||t+2>=N0);if(!rot&&!trans)continue;
     let ex=0;for(let x of X){let z=mul(g,x);stats.maxCandidateProduct=Math.max(stats.maxCandidateProduct,height[z]);if(!possible(z,Y,Nset,hi)&&++ex>b)break;}
     if(ex<=b){canS=canS||rot;canT=canT||trans;}
   }
   if(shield){stats.shieldedPairs++;if(canS&&canT)stats.shieldedBoth++;}
   else{stats.disjoint++;if(canS)stats.rotation++;if(canS&&canT)stats.both++;}
 }
 for(let AA of As){const A=AA.map(x=>put(...x)),NA=nb(A);if(NA.length!==n)throw Error('large size');
   for(let v of HH){const Y=[...NH,...v.N];if(fits(A,Y,b))stats.smallPairFits++;}
   const syms=A.map(x=>mul(x,iv(ref(A[0])))).filter(g=>subset(translate(g,A.map(ref)),A));
   if(!syms.length)throw Error('missing reflection');
   const close=places(A).filter(v=>!v.N.some(x=>NA.includes(x)));stats.nearA+=close.length;
   const completed=new Set();
   function test(B,C,type){if(C.N.some(x=>NA.includes(x)||B.N.includes(x)))return;
     const k=[sig(B.X),sig(C.X)].sort().join('|');if(completed.has(k))return;completed.add(k);
     stats[type]++;marks(A,[...A,...B.X,...C.X],[...NA,...B.N,...C.N]);}
   for(let B of close){
     marks(A,A,[...NA,...B.N],true);
     for(let g of syms){
       const y=translate(g,B.X.map(ref));test(B,{X:y,N:nb(y)},'swapped');
       if(!possSubset(y,B.X))continue;stats.fixedFirst++;
       for(let C of close){if(possSubset(translate(g,C.X.map(ref)),C.X))test(B,C,'fixedTriple');}
       for(let z of HH){const X=translate(B.g,z.X);if(possSubset(translate(g,X.map(ref)),X))test(B,{X,N:nb(X)},'fixedTriple');}
     }
   }
 }
 return {k,n,b,...stats,gcdTests};
}
module.exports={tripleCase};
