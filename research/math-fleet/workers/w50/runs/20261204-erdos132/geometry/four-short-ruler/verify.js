'use strict';
const F=require('./palette-charts.js'),R=require('./rational-hosts.js'),U=require('./partial-hosts.js');
function grade(){
 const r=R.pointCensus(),low=U.partial([1,4,9,16],true),exceptions=[];
 for(const line of r.lines){const z=F.charts()[line.i],equation=line.C[0];if(equation[0]!==-7||equation[1]!==1||equation[2]!==0)throw Error('unhandled line');
  const known=z.K.filter(e=>e[2]===0).map(e=>(e[0]+7*e[1])/z.D);if(known.length!==7||known.some(k=>!Number.isInteger(k)))throw Error('nonstandard pencil');
  exceptions.push(U.partial(known,false));}
 if(low.fail||exceptions.some(z=>z.fail)||r.large.some(z=>z.fail))throw Error('two rare lengths missing');
 return {charts:r.charts,isolatedChartPoints:r.charts.reduce((s,c)=>s+c.points,0),positiveDistinctPalettes:r.palettes,eligible:r.eligible.length,large:r.large,lines:r.lines,low,exceptions};
}
if(require.main===module)console.log(JSON.stringify(grade(),null,2));
module.exports={grade};