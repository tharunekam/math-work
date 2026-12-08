'use strict';
const {integerPolynomials}=require('../verify_eight_seven_chords.js');
const {realAlgebraicBoxes}=require('../two_triangle_real_algebraic.js');
const {modelZeroPencil}=require('./pencil.js');
const {projectionAlgebra}=require('./projection-algebra.js');
const {modelZeroAtoms}=require('./u-atoms.js');
const {modelZeroIntervals}=require('./intervals.js');
const {modelZeroMutual}=require('./mutual.js');
function gradeSlice(start,atoms,F,K,A,iv,mu,boxes){
 const result=[];for(let i=start;i<Math.min(start+5,atoms.length);i++){
  const a=atoms[i],raw=iv(a,K,A,F,boxes,19);result.push({i,f:a.f,fibers:mu(a,raw,K,F,boxes)});
 }return result;
}
module.exports={gradeSlice};
if(require.main===module){const F=integerPolynomials(),K=modelZeroPencil(),A=projectionAlgebra(F),rows=Array.from({length:32},(_,i)=>require('./rows/u-'+i+'.json').rows).flat(),atoms=modelZeroAtoms(rows,F).atoms;const start=Number(process.argv[2]);if(!Number.isInteger(start)||start<0||start>=atoms.length||start%5)throw Error('start must be a multiple of five');console.log(JSON.stringify(gradeSlice(start,atoms,F,K,A,modelZeroIntervals,modelZeroMutual,realAlgebraicBoxes),null,2));}
