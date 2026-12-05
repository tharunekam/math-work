'use strict';
const fs = require('node:fs');
const crypto = require('node:crypto');
const formula = fs.readFileSync(process.argv[2]);
const expected = '0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729';
if (crypto.createHash('sha256').update(formula).digest('hex') !== expected) throw Error('original formula');
const rows = formula.toString().split(/\r?\n/).filter(s => /^-?\d/.test(s))
  .map(s => s.trim().split(/\s+/).map(Number).slice(0,-1));
const check = function check(rows,g,raw){const p=rows.filter(r=>r[0]>0),neg=rows.filter(r=>r[0]<0),bits=Array.from({length:279},(_,i)=>1n<<BigInt(i)),pair=Array(279).fill(0n),tri=Array.from({length:279},()=>Array(279).fill(0n));let u=0n;for(let r of neg){let a=r.map(x=>-x);if(a.length===1)u|=bits[a[0]];else if(a.length===2){pair[a[0]]|=bits[a[1]];pair[a[1]]|=bits[a[0]]}else for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)tri[a[i]][a[j]]|=bits[a[3-i-j]]}const mask=p.map(r=>r.reduce((v,x)=>v|bits[x],0n)),red=[];let rm=0n,blue=u;for(const x of g)if(x<0)blue|=bits[-x];function more(bs,x){if(bs&bits[x])throw Error('bad red');let b=bs|pair[x];for(const y of red)b|=tri[x][y];return b}for(const x of g)if(x>0){blue=more(blue,x);red.push(x);rm|=bits[x]}let cur=0,conflicts=0,forced=0,branch=0;function go(bs,rs){if(2*cur>=raw.length)throw Error('short certificate');let e=(raw[2*cur]|raw[2*cur+1]<<8)-1;cur++;if(!p[e]||(mask[e]&rs))throw Error('invalid AP');let n=0;for(let x of p[e]){if(bs&bits[x])continue;n++;let b=more(bs,x);red.push(x);go(b,rs|bits[x]);red.pop();bs|=bits[x]}if(!n)conflicts++;else if(n===1)forced++;else branch++}go(blue,rm);if(cur*2!==raw.length)throw Error('extra certificate');return {nodes:cur,conflicts,forced,branch}};
console.log(JSON.stringify(check(rows, JSON.parse(process.argv[3]), fs.readFileSync(process.argv[4]))));
