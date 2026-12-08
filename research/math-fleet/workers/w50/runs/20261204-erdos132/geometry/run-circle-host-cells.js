'use strict';
const fs=require('fs'),path=require('path');
const [driver,root,start0,step0]=process.argv.slice(2),G=require(path.resolve(driver)),B=G.bank(),H=JSON.parse(fs.readFileSync(path.join(root,'supports.json'))).supports;
for(let k=Number(start0);k<H.length;k+=Number(step0)){
 const K=String(k).padStart(3,'0'),raw=path.join(root,'bernstein-'+K+'.json'),exact=path.join(root,'exact-'+K+'.json');
 let rows;
 if(fs.existsSync(raw))rows=JSON.parse(fs.readFileSync(raw));else{
 rows=[];for(let i=k;i<Math.min(k+4,H.length);i++)rows.push(G.direct(B,H[i],i));fs.writeFileSync(raw,JSON.stringify(rows));}
 const tails=rows.filter(r=>r.results.some(z=>z.zeroNorm||z.overflow||z.tails?.length));
 if(tails.length&&!fs.existsSync(exact)){const v=tails.map(r=>G.exact(B,H[r.index],r));fs.writeFileSync(exact,JSON.stringify(v));console.log(k,'exact',v.filter(r=>r.wild||r.real.some(t=>t.unresolved.length)).map(r=>r.index));}
}
