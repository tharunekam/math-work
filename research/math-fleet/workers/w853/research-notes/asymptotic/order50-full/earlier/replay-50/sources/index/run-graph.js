"use strict";
const fs=require('node:fs'),path=require('node:path'),load=name=>fs.readFileSync(path.join(__dirname,name),'utf8');
const {open}=require('./order50-graph'),o=open(load),L=Number(process.argv[2]),fromCache=process.argv.includes('--cached-derived');
if(![46,48].includes(L))throw Error('this checkpoint covers 46 and 48');
const file='scalar'+L+'/scalar-'+L+'.json',stored=JSON.parse(load(file)),fresh=fromCache?stored:o.materialize(L);if(JSON.stringify(fresh)!==JSON.stringify(stored))throw Error('local and scalar threshold replay mismatch');
const r=o.close(L,fresh);const expected=L===46?[75672,4086,178,"181515"]:[241597,17164,274,"77534"];
if(r.statistics.length!==1||r.statistics[0].visits!==expected[0]||r.leaves!==expected[1]||r.planes.length!==expected[2]||String(r.minimumBillionths)!==expected[3])throw Error('unrounded replay discrepancy');console.log(JSON.stringify(r));