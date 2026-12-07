import {integralSignedWordCounts} from '../../geometry/signed-integral-word-counts.mjs';
import {pathToFileURL} from 'node:url';
function streamMoments(K,wordCount){
 const totals=Array.from({length:K+1},()=>[0,0n,0n]);let representatives=0;
 function tally(h,w,multiplicity){if(h>K)return;const t=totals[h];t[0]+=multiplicity;t[1]+=BigInt(multiplicity)*w;t[2]+=BigInt(multiplicity)*w*w;}
 function add(A,r){if(r>K)return;representatives++;const v=wordCount(A);
  if(v.projectiveHeight!==r)throw Error('chart length');
  if(A.includes(0)){tally(v.h,v.signed,1);const w=wordCount(A.map(x=>-x));tally(w.h,w.signed,1);}else tally(v.h,v.signed,2);
 }
 const S=([a,b,c,d])=>[b,-a,d,-c],T=([a,b,c,d],e)=>[a,b+e*a,c,d+e*c];
 function visit(A,r,e){if(r>=K)return;const x=T(A,e),y=S(x);add(x,r+1);add(y,r+2);visit(x,r+1,e);
  if(r+2>K)return;const z=T(y,e),w=S(z);add(w,r+2);add(z,r+3);visit(w,r+2,-e);}
 const I=[1,0,0,1];add(I,0);add(S(I),1);visit(I,0,1);visit(I,0,-1);
 let a=0,b=1;for(let i=0;i<K+4;i++)[a,b]=[b,a+b];if(K>=2&&representatives!==2*a-6)throw Error('tree count');
 return {K,representatives,rows:totals.map(([g,f,m],r)=>[r,g,String(f),String(m)])};
}
export function integralMarkedMoments(K){return streamMoments(K,integralSignedWordCounts);}
if(process.argv[1]&&pathToFileURL(process.argv[1]).href===import.meta.url)console.log(JSON.stringify(integralMarkedMoments(Number(process.argv[2]||29))));
