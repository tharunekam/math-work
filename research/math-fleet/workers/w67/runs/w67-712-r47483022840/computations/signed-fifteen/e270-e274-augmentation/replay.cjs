const fs=require('node:fs'),path=require('node:path'),load=f=>fs.readFileSync(path.join(__dirname,f),'utf8'),words=load('ordinary274.txt').trim().split('\n'),r=JSON.parse(load('receipt.json')),marked=require('./marked.cjs'),C=require('./e275/conflict.cjs'),D=require('./e275/domains.cjs')(15);
for(let i=0;i<words.length;i++){
 const w=words[i];if(!/^[01]{455}$/.test(w)||w.split('1').length!==275)throw Error('input');
 const a=marked.solve(marked.markedDomains(w)),b=C(D.prepare(w,4),4);
 if(a.status!=='UNSAT'||b.status!=='UNSAT'||a.nodes!==r.marked[i]||b.nodes!==r.unrestricted[i])throw Error('case '+i);
}console.log(JSON.stringify({parents:words.length,markedNodes:r.marked.reduce((a,b)=>a+b),unrestrictedNodes:r.unrestricted.reduce((a,b)=>a+b)}));
