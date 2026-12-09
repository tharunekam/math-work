'use strict';
const {field,gramBasis}=require('../../certificates/ten-core-nine/fields/fiber-identities.js');
const {finite}=require('./six-core-nine-moving.cjs');
function run(){
 const K=field(['0','1']),lineWord=[];
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)lineWord.push(j-i-1);
 const lineRecord={f:['0','1'],lengths:[1,4,9,16,25,36,49].map(x=>[String(x)])};
 const points=[[0,0],[1,0],[2,0],[0,1],[1,1],[2,1]],palette=[1,2,4,5,3,8,9],rectangleWord=[];
 for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
  const squared=(points[i][0]-points[j][0])**2+(points[i][1]-points[j][1])**2;
  rectangleWord.push(palette.indexOf(squared));
 }
 const result={lineWord:lineWord.join(''),
  lineBasis:gramBasis(lineWord,lineRecord.lengths.map(K.coefficients),K),
  lineGrade:finite(lineWord,lineRecord),
  rectangleWord:rectangleWord.join(''),
  rectangleBasis:gramBasis(rectangleWord,palette.map(x=>K.coefficients([String(x)])),K)};
 if(result.lineBasis!==null||!result.lineGrade.empty||!result.rectangleBasis)throw Error('Gram-basis regression');
 return result;
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run()));
