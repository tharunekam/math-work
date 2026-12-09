'use strict';
const fs=require('fs'),path=require('path');
const {classify}=require('../../twelve-core-extensions/quadratic-observers.js');
const cores=JSON.parse(fs.readFileSync(path.join(__dirname,'triangular-cores.json'),'utf8'));
const rows=cores.map(core=>({pattern:core.pattern,solution:core.solution,...classify(core,9)}));
console.log(JSON.stringify(rows));
