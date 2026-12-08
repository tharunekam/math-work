import {census} from './twenty-two-ten-budgets.mjs';
import {inputKeys, solveBlock} from './twenty-two-tomography.mjs';
const z=census(22,10,19),r=z.find(q=>q.b.join()==='0,1,1,2,3,2,1');
if(r.cases.length!==7)throw Error('expected seven four-direction profiles');
const out=solveBlock(inputKeys([r]));
if(out.some(x=>x.orbits))throw Error('unexpected digit orbit');
console.log(JSON.stringify(out,null,2));
