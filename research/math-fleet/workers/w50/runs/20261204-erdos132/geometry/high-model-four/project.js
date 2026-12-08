'use strict';
const {integerPolynomials}=require('../verify_eight_seven_chords.js'),{modelZeroPencil}=require('../high-model-zero/pencil.js'),{projectionAlgebra}=require('../high-model-zero/projection-algebra.js'),{modelZeroProject}=require('../high-model-zero/project.js'),{projectRows}=require('../high-model-zero/project-rows.js'),{modelFourHost}=require('./host.js'),{bezoutResultant}=require('./bezout-resultant.js');
function projectFour(index){const F=integerPolynomials(),K=modelZeroPencil(modelFourHost),A=projectionAlgebra(F);A.resultant=bezoutResultant(F);return projectRows(index,modelZeroProject(K,A,F));}
module.exports={projectFour};
if(require.main===module)console.log(JSON.stringify(projectFour(Number(process.argv[2])),null,2));
