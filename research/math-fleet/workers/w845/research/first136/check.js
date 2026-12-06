"use strict";
function replay(record) {
 const H=record.unshifted_through,rows=record.rows;
 if(!Number.isSafeInteger(H)||H<0||rows.length!==9)throw Error("horizon or row count");
 let stage=Array.from({length:10},()=>Array(H+1).fill(0n));stage[0][0]=1n;
 for(let w=1;w<=9;w++){let word=rows[w-1];if(word.length!==Math.floor(H/w)||/[^+-]/.test(word))throw Error("raw row at weight "+w);
 for(let n=0;n<=H;n++){let v=stage[w-1][n];for(let k=1;k*w<=n;k++)v+=(word[k-1]==="+"?1n:-1n)*stage[w-1][n-k*w];stage[w][n]=v;}}
 const got=stage[9].map((c,n)=>{if(c>1n||c< -1n)throw Error("nonflat at "+n);return Number(c);});
 if(record.coefficients&&JSON.stringify(got)!==JSON.stringify(record.coefficients))throw Error("coefficient mismatch");return got;
}
if(typeof require!=="undefined"&&require.main===module){const fs=require("node:fs"),input=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),c=replay(input);console.log(JSON.stringify({unshifted_through:input.unshifted_through,official_shifted_through:input.unshifted_through+9,checked:c.length,histogram:[-1,0,1].map(v=>c.filter(q=>q===v).length),terminal:c.at(-1)}));}
