'use strict';
const {scaledPentagonKernel}=require('./scaled-kernel.js'),{integerPolynomials}=require('../verify_eight_seven_chords.js'),{realAlgebraicBoxes}=require('../two_triangle_real_algebraic.js'),{pentagonRealField}=require('./real-radical-field.js'),{gradePentagonCollision}=require('./scaled-collisions.js');
function collisionGrade(old,K,F,boxes,mk,grade){
 const pieces=[];for(let f of old.map(s=>s.split(',').map(BigInt))){for(let i=0;i<pieces.length&&f.length>1;i++){const g=pieces[i],d=F.gcd(g,f);if(d.length<=1)continue;f=F.quo(f,d);if(d.length!==g.length){pieces[i]=d;pieces.push(F.quo(g,d));}}if(f.length>1)pieces.push(f);}
 const out=[];for(const f of pieces){const roots=boxes(f,F,128).boxes;for(let i=0;i<roots.length;i++)out.push({f:f.join(','),root:i,grades:[[0,1,2],[0,1,3]].map(a=>grade(f,i,a,K,F,boxes,mk))});}return out;
}
module.exports={collisionGrade};
if(require.main===module){const report=collisionGrade(require('./scaled-angle-counts.json').possibleOldCoincidence,scaledPentagonKernel(),integerPolynomials(),realAlgebraicBoxes,pentagonRealField,gradePentagonCollision);require('node:assert/strict').deepEqual(report,require('./scaled-collision-receipt.json'));console.log(JSON.stringify(report));}
