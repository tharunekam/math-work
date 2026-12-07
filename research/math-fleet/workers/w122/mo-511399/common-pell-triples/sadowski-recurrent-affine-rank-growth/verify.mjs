import {readFileSync} from 'node:fs';
import {verifyGeometric} from './geometric.mjs';
import {affineChecks} from './affine.mjs';
import {quarterPell,integerAffinePell,integralQuarterControl} from './pell.mjs';

const data=JSON.parse(readFileSync(new URL('./certificate.json',import.meta.url),'utf8'));
console.log(JSON.stringify({geometric:verifyGeometric(), affine:affineChecks(data), pell:quarterPell(), integralParameters:integerAffinePell(), quarterControl:integralQuarterControl()},null,2));
