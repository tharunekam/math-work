"use strict";
function verify(core,read){const K=core.eng.assemble(50,core.A,core.d),sources={...K.std,'static50.js':read('high/static50.js'),'reflection-scale.js':read('high/reflection-scale.js')};const R=K.runtime({sources,data:K.data});
 R.get('range-kernels');R.call('static50');const cap={capacity:R.data['high-capacity-58.json'],reflectionLadder:R.data['reflection-ladder51.json']};
 const block=R.get('cutoff-58-block').verify(R.data['natural-profile/profile.json'],R.get('interpolation-shape'));
 if(JSON.stringify(cap)!==JSON.stringify(JSON.parse(read('high/capacity50.json')))||JSON.stringify(block)!==JSON.stringify(JSON.parse(read('reflected/reflected50.json'))))throw Error('continuum mismatch');
 return {n:50,from:'.054',lowest:block.shelves.reduce((a,b)=>Math.min(a,b.adjustedLower),2),weightedThrough:block.interval[1],weightedCapacity:cap.capacity.shelves.length,globalLadder:cap.reflectionLadder.finalThreshold};
}
module.exports={verify};