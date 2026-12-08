'use strict';
const {projection,charts}=require('./high-projection.js'),H=require('./high-physical.js'),L=require('./low-physical.js');
function total(high,low,support){
 if(high.length!==26||support.batches.length!==low.length)throw Error('missing chart');
 let roots=0,points=0,seven=0,physical=0,mostFree=0;const exceptional=[];
 for(const [i,q]of high.entries()){const {steps,grade}=q;if(i!==steps.i||i!==grade.i||steps.roots.length!==grade.roots||steps.maximumWords>=7)throw Error('uncertified high chart');
  roots+=grade.roots;points+=grade.stats.positive;seven+=grade.stats.seven;physical=Math.max(physical,grade.stats.maximumPhysical);mostFree=Math.max(mostFree,grade.stats.maximumFree);
  if(grade.unrestricted.length||grade.hits.length)exceptional.push({i,unrestricted:grade.unrestricted,hits:grade.hits});}
 let seen=0,palettes=0,maxPool=0;const lowHits=[];
 for(const q of low){if(q.start!==seen||q.lo!==0||q.hi<=0||q.hi>200)throw Error('low-root batch gap');seen+=q.hi;palettes+=q.palettes;maxPool=Math.max(maxPool,q.maximum);if(q.hits.length)lowHits.push(q);}
 if(seen!==support.steps||support.maximum>=7)throw Error('missing low roots');
 return {high:{charts:high.length,roots,positivePaletteSections:points,sevenWordSections:seven,maximumSignedCount:physical,maximumUnrestrictedWords:mostFree,exceptional},low:{genericRows:support.rows,stepPolynomials:support.polynomials,roots:seen,sevenUnsignedPalettes:palettes,maximumSignedCandidatePool:maxPool,hits:lowHits}};
}
function main(recompute=false){const high=[];for(let i=0;i<charts().length;i++){const tag=String(i).padStart(2,'0'),steps=recompute?projection(i):require('./high-steps-'+tag+'.json'),grade=recompute?H.batch(i,steps):require('./high-physical-'+tag+'.json');high.push({steps,grade});}
 const support=require('./low-steps.json'),low=[];
 let roots;if(recompute){const all=L.supports();if(all.roots.length!==support.steps)throw Error('recomputed low support');roots=all.roots;}
 for(const tag of support.batches){const k=Number(tag);if(recompute){const subset=roots.slice(k,k+200);low.push({start:k,...L.batch(subset,0,subset.length)});}else low.push(require('./low-physical-'+tag+'.json'));}
 return total(high,low,support);
}
if(require.main===module){const result=main(process.argv.includes('--recompute'));console.log(JSON.stringify(result,null,2));if(result.high.exceptional.length||result.low.hits.length)process.exitCode=1;}
module.exports={total,main};