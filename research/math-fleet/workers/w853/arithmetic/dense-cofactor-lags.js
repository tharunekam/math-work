'use strict';
const {verify}=require('./exact-cofactor-lags');
const {allFirstMinors}=require('./dense-first-minors');
const rows=[];
for(let n=Number(process.argv[2]);n<=Number(process.argv[3]||process.argv[2]);n++)rows.push(verify(n,allFirstMinors));
console.log(JSON.stringify(rows,null,2));
