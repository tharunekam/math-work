import {readFileSync} from 'node:fs';
import {prepareAugmented} from './augmented-intersections/verify-augmented-leaves.mjs';
import {verifyMarkedLeaf} from './fragment-intersection/verify-fragment-contradiction.mjs';
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const data=read('./partial-signed-physical-obstructions.json');
for(const k of [1660,1664]){
 const E=prepareAugmented(k),{N,rep,opp,add,sub}=E.G;
 const subset=data.proofs.filter(r=>r.primary===k);
 for(const row of subset){
  const proof=read('./'+row.source).proof,D=E.baseDefects.slice();
  for(const [d,t] of row.antecedents){if(d<=0||d>=N||rep[d]!==d||t<0||t>=N||d!==Math.min(d,rep[add(d,t)],rep[sub(d,t)]))throw Error('Input is not a canonical signed orbit');
   for(const a of [d,rep[add(d,t)],rep[sub(d,t)]]){if(D[a]>=0&&D[a]!==t)throw Error('Contradictory antecedent');D[a]=D[opp[a]]=t;}}
  const actual=verifyMarkedLeaf({...E,baseDefects:D,secondary:E.primary},proof);
  if(JSON.stringify(actual)!==JSON.stringify(row.replay))throw Error('A full native table was necessary for the proof');
 }
 console.log(JSON.stringify({primary:k,checked_reduced_conditional_proofs:subset.length}));
}
