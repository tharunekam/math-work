import {ringTable} from './eleven-regular-rim.mjs';
import {realCyclotomic} from '../../certificates/fourteen-core-through-24/polygon-real.mjs';

for(const n of [14,15]){
 const row=ringTable(n,9,realCyclotomic,undefined,false,7);
 if(row.options.length)throw Error('unexpected exterior point for order '+n);
 console.log(JSON.stringify({n,matched:row.first,located:row.located,external:row.options.length}));
}
