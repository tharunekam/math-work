'use strict';
const {generateBig} = require('./wide-integers.js');

const [height, parityArg] = process.argv.slice(2);
const parity = Number(parityArg);
if (!/^\d+$/.test(height) || ![0,1].includes(parity))
    throw Error('Usage: node export-wide.js HEIGHT PARITY');
const data = generateBig(height, parity, 4);
const lines = [`${data.n} ${data.F} ${data.classes.length}`];
for (const [p, classes] of data.classes) {
    lines.push(`${p} ${classes.length}`);
    for (const group of classes) lines.push(`${group.length} ${group.join(' ')}`);
}
process.stdout.write(lines.join('\n')+'\n');
