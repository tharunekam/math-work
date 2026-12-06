'use strict';
const fs=require('fs');
const crypto=require('crypto');
// Byte-identical audit body from f65ee377e182175e391cc5ba20241d8388245a4d,
// near-1508/native-driver/engine.cjs, shared by the W117 frontier-6 work.
function audit(rows,g,raw){const P=rows.filter(r=>r[0]>0),bits=Array.from({length:279},(_,i)=>1n<<BigInt(i)),pair=Array(279).fill(0n),tri=Array.from({length:279},()=>Array(279).fill(0n));let blue=0n;for(const c of rows)if(c[0]<0){const a=c.map(x=>-x);if(a.length===1)blue|=bits[a[0]];else if(a.length===2){pair[a[0]]|=bits[a[1]];pair[a[1]]|=bits[a[0]]}else for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)tri[a[i]][a[j]]|=bits[a[3-i-j]]}const masks=P.map(r=>r.reduce((m,x)=>m|bits[x],0n)),reds=[],suffix=[],open=[];let rm=0n;for(const x of g)if(x<0)blue|=bits[-x];function redNext(b,x){if(b&bits[x])throw Error('red already blue');b|=pair[x];for(const y of reds)b|=tri[x][y];return b}for(const x of g)if(x>0){blue=redNext(blue,x);rm|=bits[x];reds.push(x)}let at=0,conflicts=0,forced=0,branch=0;function walk(b,r){if(2*at===raw.length){open.push(suffix.slice());return}const e=(raw[at*2]|raw[at*2+1]<<8)-1;at++;if(!P[e]||masks[e]&r)throw Error('bad ordinal');let width=0,position=suffix.length;for(const x of P[e]){if(b&bits[x])continue;width++;const child=redNext(b,x);reds.push(x);suffix.push(x);walk(child,r|bits[x]);reds.pop();suffix.pop();suffix.push(-x);b|=bits[x]}suffix.length=position;if(!width)conflicts++;else if(width===1)forced++;else branch++}walk(blue,rm);if(2*at!==raw.length)throw Error('trailing source');return{nodes:at,conflicts,forced,branch,open}};

const [source,guard,prefix,output]=process.argv.slice(2);
const original=fs.readFileSync(source);
if(crypto.createHash('sha256').update(original).digest('hex')!=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729')throw Error('source SHA-256');
const rows=original.toString().trimEnd().split('\n').slice(1).map(l=>l.split(' ').slice(0,-1).map(Number));
const tape=fs.readFileSync(prefix);
if(tape.length%2)throw Error('truncated word');
fs.writeFileSync(output,JSON.stringify(audit(rows,JSON.parse(fs.readFileSync(guard)),tape)));
