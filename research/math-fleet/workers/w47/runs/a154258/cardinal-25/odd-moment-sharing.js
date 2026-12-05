'use strict';
// Replay the W47 odd moment-sharing condition on the pinned finite-cover search.
// The old sources must be from 8ff41dc474b566dd4beb0c2f0e03e8baa6dd0b68;
// all partitions are required before promoting the whole-progression budget.
// This cannot be used for arbitrary finite pointwise covers.
const fs=require('node:fs'), path=require('node:path'), vm=require('node:vm');
const [parity,budget,three,five]=process.argv.slice(2).map(Number);
if(![0,1].includes(parity)||budget!==29||![-1,0,1,2].includes(three)||![-1,0,1,2,3,4].includes(five))throw Error('Usage: node odd-moment-sharing.js PARITY 29 THREE FIVE');
const base=fs.readFileSync(path.join(__dirname,'finite-cover-sharing.js'),'utf8');
const ap=fs.readFileSync(path.join(__dirname,'ap-only.js'),'utf8');
const f=base.replace('q>2*K','q>2*K-3').replace('Math.ceil(factors[j]/2)','(factors[j]+3)/2');
const g=ap.replace('q<=2*budget','q<=2*budget-3');
if(f===base||g===ap)throw Error('Pinned source does not match patches');
function load(src,req) {
 const mod={exports:{}};
 vm.runInThisContext('(function(require,module,exports){'+src+'\n})')(req,mod,mod.exports);
 return mod.exports;
}
const engine=load(f,()=>{throw Error('Unexpected engine require')});
const a=load(g,()=>engine);
const original=engine.generate(1e15,parity,4),matrix=a.applyWholeProgressionCondition(original,budget);
const periodMap=Object.fromEntries(matrix.classes.map(([p])=>[p,a.leastPeriod(p).factors]));
const r=engine.search(matrix,budget,[157,503,2309],[[3,three],[5,five]],'deep',Infinity,periodMap);
console.log(JSON.stringify({parity,budget,three,five,retained:matrix.classes.length,...r}));
// First six exact partitions completed, parity=0, budget=29, three=-1.
// five: -1,0,1,2,3,4; all feasible:false, retained:213.
// nodes: 1929,3422,3333,4393,4105,3247; cuts equal nodes; pruned=0.
// These are partial coverage of 48 required cases, no cardinal promotion.
