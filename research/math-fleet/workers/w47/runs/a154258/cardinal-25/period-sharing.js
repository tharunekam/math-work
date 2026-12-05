'use strict';
const {generate,search} = require('./finite-cover-sharing.js');
const {leastPeriod,applyWholeProgressionCondition} = require('./ap-only.js');
const [parity,budget,three,five] = process.argv.slice(2).map(Number);
if(![0,1].includes(parity)||!Number.isInteger(budget)||budget<3||budget>40||
   !Number.isInteger(three)||three< -1||three>2||!Number.isInteger(five)||five< -1||five>4) {
    throw Error('Usage: node period-sharing.js PARITY BUDGET THREE FIVE');
}
const matrix = applyWholeProgressionCondition(generate(1000000000000000,parity,4),budget);
const periodFactors = Object.fromEntries(matrix.classes.map(([p]) => [p,leastPeriod(p).factors]));
// A q appearing in any selected period must appear in at least ceil(q/2)
// selected periods of the full minimal cover. The relaxation allows free
// slots to supply all as-yet missing q factors simultaneously.
const result = search(matrix,budget,[157,503,2309],[[3,three],[5,five]],'deep',Infinity,periodFactors);
console.log(JSON.stringify({parity,budget,three,five,explicit:matrix.classes.length,...result}));
