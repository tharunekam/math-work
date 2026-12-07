import {readFileSync} from 'node:fs';
import {integralSignedWordCounts} from './signed-integral-word-counts.mjs';
import {parabolicLiftLane} from './verify-third-translation-family.mjs';
function measure(n,k0,cut,lane=0,lanes=1){
 const names=['positive','negative','projective'], vals=names.map(()=>({distance:null,strings:0n,representatives:0,witness:null}));
 const r=parabolicLiftLane(n,k0,cut,lane,lanes,W=>{
  if(BigInt(W[0])*BigInt(W[3])-BigInt(W[1])*BigInt(W[2])!==1n)throw Error('determinant');
  const mod=x=>(x%n+n)%n;if(W.some((x,i)=>mod(x)!==[1,k0,0,1][i]))throw Error('residue');
  const a=integralSignedWordCounts(W), b=integralSignedWordCounts(W.map(v=>-v));
  const dat=[[a.h,a.signed],[b.h,b.signed],[a.projectiveHeight,a.projective]];
  dat.forEach(([h,s],i)=>{if(h>cut)return;const u=vals[i];if(u.distance===null||h<u.distance){u.distance=h;u.strings=0n;u.representatives=0;u.witness=i===1?W.map(v=>-v):W;}if(h===u.distance){u.strings+=s;u.representatives++;}});
 });
 const out=Object.fromEntries(vals.map((v,i)=>[names[i],{...v,strings:String(v.strings)}]));
 return {n,k0,cut,lane,lanes,normalizedCandidates:r.matrices,...out};
}
const rows=JSON.parse(readFileSync(new URL('borel-census/reciprocal-far-exponents.json',import.meta.url),'utf8'));
const n=process.argv[2]===undefined?null:Number(process.argv[2]);for(const r of rows.filter(z=>n===null||z.n===n)){const actual=measure(r.n,r.k0,r.cut,r.lane,r.lanes);if(JSON.stringify(actual)!==JSON.stringify(r))throw Error('distance replay failed '+r.n+'/'+r.k0);console.log(JSON.stringify(actual));}
