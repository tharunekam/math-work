'use strict';
const {integerPolynomials}=require('../verify_eight_seven_chords.js');
const {modelZeroPencil}=require('./pencil.js');
const {projectionAlgebra}=require('./projection-algebra.js');
const {modelZeroProject}=require('./project.js');
function projectRows(index,P){
  if(!Number.isInteger(index)||index<0||index>=32)throw Error('index must be between 0 and 31');
  const rows=[];
  for(let h=16*index;h<16*(index+1);h++){const i=h>>6,j=(h>>3)&7,k=h&7;rows.push({i,j,k,...P.solve(i,j,k)});}
  return {index,rows};
}
module.exports={projectRows};
if(require.main===module){
  const F=integerPolynomials(),K=modelZeroPencil(),P=modelZeroProject(K,projectionAlgebra(F),F);
  console.log(JSON.stringify(projectRows(Number(process.argv[2]),P),null,2));
}
