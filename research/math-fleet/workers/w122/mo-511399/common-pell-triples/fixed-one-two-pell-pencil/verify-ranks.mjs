import assert from 'node:assert/strict';
import {selmer} from '../five-mark-1-2-53/split-descent.mjs';
for(const [p,q,primes,want] of [[87212651,146733620,[2,3,5,11,29,109,211,859,7699,7879,11069],4],[24676069,48063730,[2,3,5,11,13,19,29,61,101,919,2339,2441],0],[82978025449,164526202300,[2,3,5,11,17,59,101,109,149,239,509,1051,153574721],0]])assert.equal(selmer({p,q,primes}).rankBound,want);
console.log('Verified the base specialized rank bound four and both residual rank bounds zero.');
