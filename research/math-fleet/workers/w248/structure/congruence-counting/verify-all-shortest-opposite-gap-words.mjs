import dense from './positive-direction-integral-census.cjs';
import {integralSignedWordCounts} from '../../geometry/signed-integral-word-counts.mjs';
import {readFileSync} from 'node:fs';
export function allGapGeodesics(inputs,dense,wc){
 const work=new Map(),gens={S:[0,-1,1,0],s:[0,1,-1,0],T:[1,1,0,1],t:[1,-1,0,1]},op={S:'s',s:'S',T:'t',t:'T'};
 const mul=([a,b,c,d],[e,f,g,h])=>[a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h],inv=([a,b,c,d])=>[d,-b,-c,a],mod=(x,n)=>(x%n+n)%n;
 function spelling(A,h){let v=A;const ls=[];for(let r=h;r;r--){
  const pair=Object.entries(gens).find(([,g])=>wc(mul(v,g)).h===r-1);if(!pair)throw Error('no signed predecessor');
  v=mul(v,pair[1]);ls.push(op[pair[0]]);
 }const word=ls.reverse().join(''),B=[...word].reduce((x,y)=>mul(x,gens[y]),[1,0,0,1]);if(B.some((x,i)=>x!==A[i]))throw Error('literal word');return word;}
 for(const {n,k,gap} of inputs){if(work.has(n)||k<=gap||2*k>=n)throw Error('gap inputs');work.set(n,{n,k,gap,midpointPairs:0,points:new Map()});}
 const cost=Math.max(...inputs.map(q=>q.gap));
 function accept(n,s,a,b,c,d,len){const q=work.get(n);return len===q.gap&&Math.min(mod(b*c-a*d,n),mod(a*d-b*c,n))===q.k;}
 function detailed(n,s,A,B){const q=work.get(n);q.midpointPairs++;let W=mul(A,inv(B));if(mod(W[0],n)===n-1)W=W.map(t=>-t);
  if(mod(W[1],n)===n-q.k)W=inv(W);if(W.some((t,i)=>mod(t,n)!==[1,q.k,0,1][i]))throw Error('wrong physical residue');
  const key=W.join();if(q.points.has(key))return;const pos=wc(W),neg=wc(W.map(x=>-x));
  if(pos.h!==q.gap||neg.h!==q.gap||pos.signed!==neg.signed)throw Error('signed integral distance');
  q.points.set(key,{W,projective:String(pos.projective),signed:String(pos.signed),word:spelling(W,q.gap)});
 }
 const scan=dense(Math.ceil(cost/2),Math.min(...work.keys()),0,2**20,null,accept,{acceptLevel:n=>work.has(n),translationsOnly:true,onDetailedMatch:detailed});
 const rows=[];for(const q of work.values()){const lifts=[...q.points.values()].sort((a,b)=>a.W.join().localeCompare(b.W.join(),'en'));
  if(!lifts.length)throw Error('empty fibre');rows.push({n:q.n,k:q.k,gap:q.gap,midpointPairs:q.midpointPairs,lifts,projectiveStrings:String(lifts.reduce((s,x)=>s+BigInt(x.projective),0n)),signedStringsPerSign:String(lifts.reduce((s,x)=>s+BigInt(x.signed),0n))});}
 const {levels,...stats}=scan;return {stats,rows};
}
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url),'utf8'));
const levels=read('./all-opposite-terminal-splits-50.json').levels;
const inputs=levels.map(r=>({n:r.n,k:r.pairs[0][0]+r.pairs[0][1],gap:r.pairs[0][2]}));
const extra=read('./complete-original-signed-spectrum-1922.json');
if(extra.translation_distances[102]!==52||extra.rotated_translation_distances[51]+1!==extra.signed.length-1)throw Error('level 1922');
inputs.push({n:1922,k:102,gap:52});
console.log(JSON.stringify(allGapGeodesics(inputs,dense.denseCongruenceClasses,integralSignedWordCounts)));
