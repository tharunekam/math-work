import {polygonObservers} from '../fourteen-core-through-24/polygon-real.mjs';
import toolkit from './quadratic-observers.js';
const total=Number(process.argv[2]||9);
const rows=[];
for(const [n,center,hole] of [[12,false,-1],[13,false,0],[12,true,0],[11,true,-1]]){
 const a=polygonObservers(n,center,hole,total-6,6);
 const result=toolkit.gradeExtensions(a.base,a.options,new Set(a.palette),total,32,a.distance);
 rows.push({n,center,hole,total,assignments:a.choices,firstMatch:a.firstMatch,candidates:a.options.length,...result});
}
console.log(JSON.stringify(rows,null,2));
