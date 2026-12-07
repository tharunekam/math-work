const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const crypto = require('node:crypto');
const text = name => fs.readFileSync(path.join(__dirname, name), 'utf8');
const base = text('inputs/pairs.cjs').split('module.exports=')[0];
const script = [base, text('signatures.cjs'), text('pair-states.cjs'), text('pair-clones.cjs'), text('root-filter.cjs'),
  '({signatures216,pair216,pairClone216,profiles216,sieve216})'].join('\n');
const {signatures216,pair216,pairClone216,profiles216,sieve216} = vm.runInNewContext(script);
const grade = JSON.parse(text('inputs/graded-input.json'));
const prior = JSON.parse(text('inputs/rank19-input.json'));
const single = signatures216(grade, prior);
const rawPair = pair216(single.L);
const pairs = pairClone216(single.L, rawPair, grade);
const profiles = profiles216(single.L, pairs);
const first = sieve216(single.L, pairs, profiles, 1);
const remaining = Object.fromEntries(first.good.map((p,i)=>[i,[p]]));
const second = sieve216(single.L, pairs, remaining, 2);
let result = {initialSignatureCounts:single.raw, signedCloneSurvivors:single.cut,
  initialPairStates:rawPair.flat().reduce((sum,row)=>sum+row.length,0),
  clonedPairStates:pairs.flat().reduce((sum,row)=>sum+row.length,0),
  initialMultisets:Object.values(profiles).flat().length,
  firstCut:first.cuts.length, secondCut:second.cuts.length,
  remaining:second.good.length, survivorSHA256:crypto.createHash('sha256').update(JSON.stringify(second.good)).digest('hex')};
if (JSON.stringify(Object.values(result).slice(0,-1))!==JSON.stringify([[38,41],[19,18],24780,16801,10097,1411,7,8679]))throw Error('receipt mismatch');
console.log(JSON.stringify(result,null,2));
