import {census} from './twenty-two-ten-budgets.mjs';
import {inputKeys,solveBlock} from './twenty-two-tomography.mjs';
const spec=census(22,10,19),inputs=inputKeys(spec),rows=[];
for(let i=0;i<inputs.length;i+=10)rows.push(...solveBlock(inputs.slice(i,i+10)));
if(rows.some(x=>x.open.length))throw Error('unresolved lifted orbit');
const summary={examined:spec.reduce((s,x)=>s+x.examined,0),histograms:spec.reduce((s,x)=>s+x.cases.length,0),normalized:rows.length,nonempty:rows.filter(x=>x.orbits).length,orbits:rows.reduce((s,x)=>s+x.orbits,0),checks:rows.reduce((s,x)=>s+x.checks,0),maxDim:Math.max(...rows.map(x=>x.maxDim)),maxNodes:Math.max(...rows.map(x=>x.maxNodes))};
if(summary.orbits!==75845||summary.checks!==178871)throw Error('22-site orbit census');
const scores=rows.map(r=>[r.E,r.orbits,r.checks,r.maxDim,r.maxNodes]);console.log(JSON.stringify({summary,scores}));
