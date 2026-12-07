import dense from './positive-direction-integral-census.cjs';
import {integralSignedWordCounts} from '../../geometry/signed-integral-word-counts.mjs';
import {readFileSync} from 'node:fs';
const spectrum=JSON.parse(readFileSync(new URL('./complete-original-signed-spectrum-1805.json',import.meta.url),'utf8'));
function verify(q,dense,wc){
 const n=q.n,k=102,D=q.signed.length-1,gap=q.translation_distances[k],mod=x=>(x%n+n)%n;
 const mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h],inv=([a,b,c,d])=>[d,-b,-c,a];
 const gens={S:[0,-1,1,0],s:[0,1,-1,0],T:[1,1,0,1],t:[1,-1,0,1]},op={S:'s',s:'S',T:'t',t:'T'};
 function spelling(A,h){let v=A,letters=[];for(let r=h;r;r--){let ok=false;for(const [letter,g] of Object.entries(gens)){const z=mul(v,g);
   if(wc(z).h!==r-1)continue;v=z;letters.push(op[letter]);ok=true;break;}if(!ok)throw Error('no predecessor');}
  const word=letters.reverse().join(''),B=[...word].reduce((a,l)=>mul(a,gens[l]),[1,0,0,1]);
  if(B.some((x,i)=>x!==A[i]))throw Error('literal lift');return word;}
 let midpointPairs=0;const points=new Map();function accept(n0,s,a,b,c,d,len){return len===gap&&Math.min(mod(b*c-a*d),mod(a*d-b*c))===k;}
 function onDetailedMatch(n0,s,A,B){midpointPairs++;let W=mul(A,inv(B));if(mod(W[0])===n-1)W=W.map(x=>-x);
  if(mod(W[1])===n-k)W=inv(W);if(mod(W[0])!==1||mod(W[1])!==k||mod(W[2])||mod(W[3])!==1)throw Error('physical translation lift');
  if(points.has(W.join()))return;const v=wc(W),w=wc(W.map(x=>-x));if(v.h!==gap||w.h!==gap||v.signed!==w.signed)throw Error('shortest integral lift');
  points.set(W.join(),{W,signed:String(v.signed),projective:String(v.projective),word:spelling(W,gap)});
 }
 const scan=dense(Math.ceil(gap/2),n,0,2**20,null,accept,{acceptLevel:x=>x===n,translationsOnly:true,onDetailedMatch});
 const lifts=[...points.values()].sort((a,b)=>a.W.join().localeCompare(b.W.join(),'en'));
 if(!lifts.length)throw Error('missing midpoint witnesses');
 const split=[],cyclicAtD=[0,0];for(let e=0;e<n;e++){const p=q.translation_distances[e],m=q.rotated_translation_distances[e]+1;
  if(p===D)cyclicAtD[0]++;if(m===D)cyclicAtD[1]++;if(m===D&&p<D)split.push([e,p,m]);}
 const peak=q.signed.indexOf(Math.max(...q.signed));if(q.order!==5629867200||peak!==42||D!==52||q.signed.at(-1)!==198||q.signed.at(-2)!==1828||gap!==49||JSON.stringify(split)!==JSON.stringify([[51,51,52],[1754,51,52]])||q.violation!==null)throw Error('actual finite spectrum');
 return {n,k,D,gap,split,cyclicAtD,midpointPairs,halfwords:scan.projectiveHalfBall,lifts,signedStringsPerSign:String(lifts.reduce((s,x)=>s+BigInt(x.signed),0n)),projectiveStrings:String(lifts.reduce((s,x)=>s+BigInt(x.projective),0n))};
}
console.log(JSON.stringify(verify(spectrum,dense.denseCongruenceClasses,integralSignedWordCounts)));
