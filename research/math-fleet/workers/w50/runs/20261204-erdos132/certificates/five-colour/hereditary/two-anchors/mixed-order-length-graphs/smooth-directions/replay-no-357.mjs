import {readFileSync} from 'node:fs';
import {deepStrictEqual} from 'node:assert';
import {allDirections} from './directions.mjs';
const result=allDirections({slots:2,triangleFree:true,denominator:2**8*11**4,otherPrime:11});
deepStrictEqual(result,JSON.parse(readFileSync(new URL('no-357-receipt.json',import.meta.url),'utf8')));
console.log(JSON.stringify(result,null,2));
