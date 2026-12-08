'use strict';
const {splitWords}=require('./six-higher-model-one-concurrent-steps.js');
const {isolates,S}=require('./six-higher-model-nine-real-census.js');
function fiveEightSupports(rows,realParameter=false){if(rows.length!==512||rows.some((r,i)=>r.id!==i))throw Error('missing triple');const wild=rows.filter(q=>q.wild).map(q=>q.id),normal=rows.filter(q=>!q.wild).map(q=>({word:[q.id],cosinePolynomials:realParameter?(q.halfAnglePolynomials||[]):q.cosinePolynomials})),
 pieces=splitWords(normal),supports=[];for(const q of pieces){const recordIds=[...wild,...q.words.map(w=>w[0])];if(recordIds.length<12)continue;const roots=isolates(q.poly.map(BigInt)).filter(([a,b])=>!realParameter||a<=S&&b>=-S).map(q=>q.map(String));if(roots.length)supports.push({poly:q.poly,recordIds,realRoots:roots});}return {wild,splitPieces:pieces.length,supports};}
module.exports={fiveEightSupports};
if(require.main===module){const id=Number(process.argv[2]),dir=id===1?'five-circular-eight-equilateral':'five-circular-eight-ap-'+id,rows=Array.from({length:32},(_,i)=>require('./'+dir+'/records-'+String(16*i).padStart(3,'0')+'.json')).flat();console.log(JSON.stringify(fiveEightSupports(rows,id===1)));}
