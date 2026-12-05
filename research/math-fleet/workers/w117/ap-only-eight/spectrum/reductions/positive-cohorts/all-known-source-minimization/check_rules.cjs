'use strict';

// The input JSON is an array of already witnessed original clauses, supplied in
// the exact order recorded in manifest.json. Each line in rules.jsonl adds one
// positive-RUP consequence. The value of each array item is a signed DIMACS row.
const fs = require('node:fs');
const [inputPath, rulesPath] = process.argv.slice(2);
const clauses = JSON.parse(fs.readFileSync(inputPath, 'utf8'));
const rules = fs.readFileSync(rulesPath, 'utf8').trim().split('\n').map(JSON.parse);
for (const rule of rules) {
  const values = new Set(rule.row.map(literal => -literal));
  let closed = false;
  for (const [index, number] of rule.hints.entries()) {
    const premise = clauses[number - 1];
    if (!premise || premise.some(x => values.has(x))) throw Error('inactive hint ' + number);
    const free = premise.filter(x => !values.has(-x));
    if (free.length === 1) values.add(free[0]);
    else if (free.length === 0 && index + 1 === rule.hints.length) closed = true;
    else throw Error('non-unit hint ' + number);
  }
  if (!closed) throw Error('missing conflict');
  clauses.push(rule.row);
}
console.log('Verified positive-RUP lines:', rules.length);
