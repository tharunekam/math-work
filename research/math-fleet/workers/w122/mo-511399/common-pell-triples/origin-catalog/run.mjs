import { readFileSync, writeFileSync } from 'node:fs';
import { solveRecord, allModels, factorEngine } from './origin-catalog.mjs';

const [mode,source,destination] = process.argv.slice(2);
if (!['catalog','rich','verify-rich'].includes(mode) || !source) throw Error('Use catalog <allgens input> <result>, rich <selected allgens/counts JSON> <result>, or verify-rich <receipt>');
if (mode === 'catalog') {
  const rows = readFileSync(source,'utf8').trim().split(/\r?\n/).filter(line => / [12] \[2,(?:2|4|6|8)\] /.test(line));
  const results = rows.map(solveRecord);
  writeFileSync(destination,results.map(row => JSON.stringify(row)).join('\n')+'\n');
  console.log(JSON.stringify({records:results.length, five:results.filter(row=>row.five.length).map(row=>[row.label,row.five])}));
} else {
  const file = JSON.parse(readFileSync(source,'utf8'));
  const rows = mode === 'rich' ? file : file.curves.map(row=>[row.line,row.listed]);
  const engine=factorEngine(),counts={eligible:0,divisors:0,possible:0,integral:0,squares:0,words:0,exact:0},hist={},curves=[];
  for (const [line,listed] of rows) {
    const computed=solveRecord(line),models=allModels(computed,engine);
    counts.eligible+=computed.eligible.length;counts.words+=computed.words;counts.exact+=computed.exact;
    for(const k of ['divisors','possible','integral','squares']) counts[k]+=models[k];
    for(const row of models.models) hist[row.marks.length]=(hist[row.marks.length]||0)+1;
    curves.push({line,listed,computed,allModels:models});
  }
  const result={source:'6fedd3ab463a70e52061ebc0b04832ad19fd2e01',counts,hist,curves};
  if(mode==='verify-rich' && JSON.stringify(result)!==JSON.stringify(file))throw Error('rich receipt mismatch');
  if(mode==='rich')writeFileSync(destination,JSON.stringify(result,null,2)+'\n');
  console.log(JSON.stringify({curves:curves.length,counts,hist}));
}
