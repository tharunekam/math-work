import {generalSpectra} from './one-grade-frequency-sieve.mjs';
import {inputKeys,solveBlock} from './twenty-two-tomography.mjs';
const spec=generalSpectra(24,11,1),passed=spec.regimes.filter(x=>x.count),cases=passed.map(x=>({b:x.b,cases:x.profiles.map(E=>({E,d:x.d}))}));
const inputs=inputKeys(cases,24),rows=[];for(let i=0;i<inputs.length;i+=3)rows.push(...solveBlock(inputs.slice(i,i+3),24));
const summary={budgets:spec.regimes.length,examined:spec.regimes.reduce((s,x)=>s+x.examined,0),positive:spec.regimes.reduce((s,x)=>s+x.positive,0),histograms:passed.reduce((s,x)=>s+x.count,0),normalized:inputs.length,orbits:rows.reduce((s,x)=>s+x.orbits,0),charts:rows.reduce((s,x)=>s+x.checks,0),maxDim:Math.max(...rows.map(x=>x.maxDim)),maxNodes:Math.max(...rows.map(x=>x.maxNodes))};
if(summary.orbits!==626||summary.charts!==1618||rows.some(x=>x.open.length))throw Error('unresolved 24-site class');console.log(JSON.stringify({summary,rows},null,2));
