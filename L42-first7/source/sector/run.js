'use strict';
const assert=require('node:assert/strict'),G=require('./signed-grams'),K=require('./sector-ky-fan'), natural=require('./n46-L36-prices/original/input/high/initial/spectral.json');
const gram=G.verify(46,require('./order48/theory/scale').certifyScale),basis=K.bottomPrefixes(natural.axes),even=natural.axes.axes.find(a=>a.parity===1).brackets,odd=natural.axes.axes.find(a=>a.parity===-1).brackets;
const out={order:46,lowerEven:basis.even,lowerOdd:basis.odd,evenCap:227785000000,oddComplement:74000000000,evenComplement:50000000000,verifiedMinors:gram.lines.reduce((s,r)=>s+r.positiveLeadingMinors,0),gram};
assert(even.every(r=>r[1]<=out.evenCap)&&even.slice(0,-1).every(r=>r[1]<=out.evenComplement)&&odd.slice(0,-1).every(r=>r[1]<=out.oddComplement));assert.deepEqual(out,require('./expected.json'));assert.equal(out.verifiedMinors,528);console.log(JSON.stringify({order:46,verifiedMinors:528,lines:gram.lines.length,dimensions:[basis.even.length-1,basis.odd.length-1]}));
