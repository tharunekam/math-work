const fs=require('node:fs'),path=require('node:path'),base=__dirname;
const {encode}=require('./model/encode.cjs'),{toLrat,strictHints}=require('./hints.cjs'),emit=require('./emit-lean.cjs');
const read=f=>JSON.parse(fs.readFileSync(path.join(base,f),'utf8'));
const cnf=encode(read('model/p122.json')),cert=read('certificate.json');
if(!strictHints(cnf,cert))throw Error('LRAT is invalid');
const rows=cert.original.map(i=>cnf.clauses[i-1]);
if(JSON.stringify(rows)!==JSON.stringify(read('core.json')))throw Error('core is not a literal slice of the original CNF');
if(emit(rows,cert)!==fs.readFileSync(path.join(base,'E270Profile122.lean'),'utf8'))throw Error('Lean source mismatch');
let r={completeClauses:cnf.clauses.length,selected:rows.length,variables:new Set(rows.flat().map(Math.abs)).size,steps:cert.actions.length,hints:cert.actions.reduce((n,x)=>n+x.hints.length,0),nativeValid:true};console.log(JSON.stringify(r));
