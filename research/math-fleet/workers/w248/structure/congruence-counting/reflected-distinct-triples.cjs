'use strict';
function distinctTriple(As,Bs,Cs,n,b){
 const k=As[0].length,R=4+2*b,N0=1025;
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
 const sw=[I],vis=new Set(sw),words=[];let wave=sw;
 for(let d=1;d<=R;d++){let next=[];for(let x of wave)for(let y of star(x))if(!vis.has(y)){vis.add(y);next.push(y);}wave=next;if(d>=3)words.push(...wave);}
 const sig=X=>X.slice().sort((a,b)=>a-b).join(','),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 function subset(A,B){const s=new Set(B);return A.every(v=>s.has(v));}
 let gcdTests=0;
 function possible(x,Y,S,H){if(S.has(x))return true;if(height[x]+H<N0)return false;
   for(let y of Y)for(let sign of [1,-1]){gcdTests++;let c=0;for(let j=0;j<4;j++){c=gcd(c,matrix[x][j]-sign*matrix[y][j]);if(c&&c<N0)break;}if(!c||c>=N0)return true;}return false;}
 function possSubset(A,B){const s=new Set(B),h=Math.max(...B.map(i=>height[i]));return A.every(x=>possible(x,B,s,h));}

 function sym(A){return A.map(x=>mul(x,iv(ref(A[0])))).filter(g=>subset(translate(g,A.map(ref)),A));}
 function places(A,H){const NH=nb(H),NA=nb(A),NS=new Set(NA),gs=new Set();
   for(let x of A)for(let w of words){let u=mul(x,w);for(let z of H)gs.add(mul(u,iv(z)));}
   const out=new Map;for(let g of gs){const X=translate(g,H),N=translate(g,NH);if(N.some(y=>NS.has(y)))continue;out.set(sig(X),{g,X,N});}return [...out.values()];
 }
 const stats={R,pairChecks:0,pairFixed:0,isolatedSmallFits:0,isolatedNearbySmallFits:0,shieldedPairs:0,shieldedBoth:0,disjoint:0,rotation:0,both:0,maxTrace:0,maxCandidateProduct:0};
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

 const cache=new Map();function options(A,B){const key=sig(A)+'|'+sig(B);if(cache.has(key))return cache.get(key);
  const S=sym(A);if(!S.length)throw Error('noninvariant component');
  const cand=places(A,B),good=[];for(let Bp of cand){const syms=S.filter(g=>possSubset(translate(g,Bp.X.map(ref)),Bp.X));if(syms.length)good.push({...Bp,syms});}
  stats.pairChecks+=cand.length;stats.pairFixed+=good.length;cache.set(key,good);return good;
 }
 for(const a of As)for(const v of Bs)for(const w of Cs){
  const A=a.map(x=>put(...x)),B=v.map(x=>put(...x)),C=w.map(x=>put(...x)),NA=nb(A),NB=nb(B),NC=nb(C);
  if(NA.length!==n)throw Error('large size');
  for(const N of [NB,NC])if(k<=N.length+b&&fits(A,N,b))stats.isolatedSmallFits++;
  for(const c of options(B,C))if(fits(A,[...NB,...c.N],b))stats.isolatedNearbySmallFits++;
  const done=new Set;
  for(const [small,other]of [[B,C],[C,B]]){
    const close=options(A,small);
    for(let X of close){
      marks(A,A,[...NA,...X.N],true);
      const Cands=[...options(A,other),...options(small,other).map(z=>({X:translate(X.g,z.X),N:translate(X.g,z.N)}))];
      for(const Y of Cands){
        if(Y.N.some(u=>NA.includes(u)||X.N.includes(u)))continue;
        if(!X.syms.some(g=>possSubset(translate(g,Y.X.map(ref)),Y.X)))continue;
        const id=[sig(X.X),sig(Y.X)].sort().join('|');if(done.has(id))continue;done.add(id);
        marks(A,[...A,...X.X,...Y.X],[...NA,...X.N,...Y.N]);
      }
    }
  }
 }
 return {k,n,b,...stats,gcdTests};
}
module.exports={distinctTriple};
