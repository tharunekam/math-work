'use strict';
const fs = require('node:fs');
const crypto = require('node:crypto');
const formula = fs.readFileSync(process.argv[2]);
const expected = '0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729';
if (crypto.createHash('sha256').update(formula).digest('hex') !== expected) throw Error('original formula mismatch');
const rows = formula.toString().split(/\r?\n/).filter(line => /^-?\d/.test(line)).map(line =>
  line.trim().split(/\s+/).map(Number).slice(0, -1));
const geometryFrontier = function getFrontier(rows,g,raw){const p=rows.filter(r=>r[0]>0),neg=rows.filter(r=>r[0]<0),bits=Array.from({length:279},(_,i)=>1n<<BigInt(i)),pair=Array(279).fill(0n),tri=Array.from({length:279},()=>Array(279).fill(0n));let u=0n;for(const r of neg){const a=r.map(x=>-x);if(a.length===1)u|=bits[a[0]];else if(a.length===2){pair[a[0]]|=bits[a[1]];pair[a[1]]|=bits[a[0]]}else for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)tri[a[i]][a[j]]|=bits[a[3-i-j]]}const masks=p.map(r=>r.reduce((v,x)=>v|bits[x],0n)),red=[],suffix=[];let rm=0n,blue=u;for(const x of g)if(x<0)blue|=bits[-x];function mark(b,x){if(b&bits[x])throw Error('impossible red');b|=pair[x];for(const y of red)b|=tri[x][y];return b}for(const x of g)if(x>0){blue=mark(blue,x);red.push(x);rm|=bits[x]}let i=0,visited=0,closed=0,forced=0,split=0;const open=[];function walk(b,r,dep){if(i*2===raw.length){open.push({depth:dep,suffix:suffix.slice(),guard:[...g,...suffix]});return}const e=(raw[i*2]|raw[2*i+1]<<8)-1;i++;if(!p[e]||masks[e]&r)throw Error('invalid partial row');visited++;const start=suffix.length;let n=0;for(const x of p[e]){if(b&bits[x])continue;n++;const b1=mark(b,x);red.push(x);suffix.push(x);walk(b1,r|bits[x],dep+1);suffix.pop();red.pop();suffix.push(-x);b|=bits[x]}suffix.length=start;if(!n)closed++;else if(n===1)forced++;else split++}walk(blue,rm,0);if(i*2!==raw.length)throw Error('overrun');return{visited,closed,forced,split,frontier:open}};
const guard = JSON.parse(process.argv[3]);
const tape = Buffer.concat(process.argv.slice(4).map(filename => fs.readFileSync(filename)));
if (tape.length % 2) throw Error('odd byte count');
console.log(JSON.stringify(geometryFrontier(rows, guard, tape), null, 2));