'use strict';
const fs = require('node:fs');
const crypto = require('node:crypto');
const source = fs.readFileSync(process.argv[2]);
const blob = crypto.createHash('sha1').update('blob ' + source.length + '\0').update(source).digest('hex');
if (blob !== '85a307e248c8fa9296d0feef52ec28afa01b1990') throw Error('Unexpected Green proof');
const score = (function(){const mask=(n)=>(1n<<BigInt(n))-1n,M=mask(218),F=mask(24),field=M=>Array.from({length:218},(_,i)=>Number(M>>BigInt(24*i)&F)),B=(v,i)=>Number(v>>BigInt(i)&1n),sh=(v,n)=>n>=0?v<<BigInt(n):v>>BigInt(-n);const stages=g=>[128,64,32,16,8,4,2,1].map(k=>[(g-1)*k,mask(k)*(mask(g*256)/mask(g*k))]);const gs=new Map([2,24,48].map(g=>[g,stages(g)]));const spread=(g,x)=>gs.get(g).reduce((a,[n,m])=>(a|sh(a,n))&m,x);const compact=(g,x)=>gs.get(g).slice().reverse().reduce((a,[n,m])=>(a&m)|sh(a&m,-n),x)&M;const reverse=x=>[1,2,4,8,16,32,64,128].reduce((a,k)=>{let m=mask(256)/((1n<<BigInt(k))+1n);return (sh(a,-k)&m)|sh(a&m,k)},x)>>38n;const marks=mask(24*218)/F;const windows=Array.from({length:15},(_,i)=>{let d=i+1;return [mask(24*15*d)/mask(24*d),24*14*d,marks&mask(24*(218-14*d))]});const AP3=[],AP15=[];for(let d=1;d<=108;d++)for(let k=0;k+2*d<218;k++)AP3.push([k,k+d,k+2*d]);for(let d=1;d<=15;d++)for(let k=0;k+14*d<218;k++)AP15.push(Array.from({length:15},(_,i)=>k+i*d));function packed(r,b){let u=M^(r|b),even=spread(24,compact(2,u)),odd=spread(24,compact(2,u>>1n)),rev=spread(24,reverse(u)),twice=spread(48,u);let rs=0n,bs=0n;for(let x=0;x<218;x++)if(B(r,x))rs+=sh(x%2?odd:even,24*(x%2?((x-1)/2+1):x/2))+sh(rev,24*(2*x-217))+sh(twice,-24*x);let R=spread(24,r),Q=spread(24,b);for(let [g,n,window] of windows){let rc=sh(R*g,-n),bc=sh(Q*g,-n);let dead=(rc|rc>>1n|rc>>2n|rc>>3n)&marks,alive=window&(marks^dead);const h=[0n,1n,2n,3n].map(i=>bc>>i&marks),l=h.map(v=>marks^v);let lo=alive&h[0]&h[1]&h[2]&l[3],hi=alive&h[3],z=[hi&l[2]&l[1],hi&l[2]&h[1],hi&h[2]&l[1],hi&h[2]&h[1]];let weights=lo;for(let j=0;j<4;j++){weights|=sh(z[j]&l[0],4*j+2);weights|=sh(z[j]&h[0],4*j+4)}bs+=weights*g}return{red:field(rs),blue:field(bs),u}}function scalar(r,b){let u=M^(r|b),red=new Array(218).fill(0),blue=red.slice(),R=Array.from({length:218},(_,i)=>B(r,i)),Q=Array.from({length:218},(_,i)=>B(b,i)),U=Array.from({length:218},(_,i)=>B(u,i));for(let a of AP3)for(let i=0;i<3;i++){if(!R[a[i]])continue;for(let j=0;j<3;j++)if(j!==i&&U[a[j]])red[a[3-i-j]]++}for(let a of AP15){let nc=0,nr=0;for(let i of a){nc+=Q[i];nr+=R[i]}if(nr||nc<7)continue;let w=4**(nc-7);for(let i of a)blue[i]+=w}return{red,blue,u}}function top(o){let best=0,bv=0;for(let i=0;i<218;i++){if(!B(o.u,i))continue;let v=(4+o.red[i])**2*(10+o.blue[i]);if(v>bv){bv=v;best=i}}return best}return{packed,scalar,top,bit:B,mask:M,spread,compact,reverse,ap3:AP3.length,ap15:AP15.length}})();
const audit = function audit(source, score) {
  const bit = Array.from({length: 218}, (_, i) => 1n << BigInt(i));
  const guards = [...source.matchAll(/lemma (s[0-9]+_[0-9]+) : C \((0x[0-9a-f]+),(0x[0-9a-f]+)\) :=\s*ck ([0-9]+) "[^"]+"/g)];
  if (guards.length !== 1110) throw Error("Expected all 1110 computational guards");
  let pairs = 0, rounds = 0, maxBlue = 0, maxRed = 0;
  const winners = [], triple = [], long = [];
  for (let d = 1; d <= 108; d++) {
    for (let x = 0; x + 2*d < 218; x++) triple.push([x,x+d,x+2*d]);
  }
  for (let d = 1; d <= 15; d++) {
    for (let x = 0; x + 14*d < 218; x++) long.push(Array.from({length:15},(_,i)=>x+i*d));
  }
  function fixedPoint(r,b) {
    while (true) {
      const red = bit.map(m => (m & r) !== 0n);
      let nextBlue = b;
      for (const t of triple) {
        if (red[t[0]] && red[t[1]]) nextBlue |= bit[t[2]];
        if (red[t[1]] && red[t[2]]) nextBlue |= bit[t[0]];
        if (red[t[0]] && red[t[2]]) nextBlue |= bit[t[1]];
      }
      const blue = bit.map(m => (m & nextBlue) !== 0n);
      let nextRed = r;
      for (const row of long) {
        let missing = -1;
        for (const i of row) {
          if (blue[i]) continue;
          if (missing !== -1) { missing = -2; break; }
          missing = i;
        }
        if (missing >= 0) nextRed |= bit[missing];
        if (missing === -1) for (const i of row) nextRed |= bit[i];
      }
      if (r === nextRed && b === nextBlue) return [r,b];
      r = nextRed; b = nextBlue; rounds++;
    }
  }
  function check(r,b) {
    const packed = score.packed(r,b);
    const ordinary = score.scalar(r,b);
    for (let i = 0; i < 218; i++) {
      if (packed.blue[i] !== ordinary.blue[i] || packed.red[i] !== ordinary.red[i]) {
        throw Error(`Mismatch at board ${pairs}, position ${i}`);
      }
      maxBlue = Math.max(maxBlue, ordinary.blue[i]);
      maxRed = Math.max(maxRed, ordinary.red[i]);
    }
    const pick = score.top(ordinary);
    if (pick !== score.top(packed)) throw Error("Maximum mismatch");
    winners.push(pick); pairs++;
  }
  for (const g of guards) {
    const r = BigInt(g[2]), b = BigInt(g[3]);
    check(r,b); check(...fixedPoint(r,b));
  }
  let seed = 4263274163;
  function random() { seed ^= seed << 13; seed ^= seed >>> 17; seed ^= seed << 5; return seed >>> 0; }
  for (let t = 0; t < 300; t++) {
    let r = 0n, b = 0n;
    for (let i = 0; i < 218; i++) {
      let a = random() % 8;
      if (a < (t % 4)) r |= bit[i];
      else if (a < 4 + (t % 3)) b |= bit[i];
    }
    check(r,b);
  }
  return {guards:guards.length, fixed_points:guards.length, random_boards:300,
    total_boards:pairs, coordinate_field_comparisons:pairs*436, strict_rounds:rounds,
    red_progressions:triple.length, blue_progressions:long.length,
    max_fields:[maxRed,maxBlue], winners};
};
const results = audit(source.toString('utf8'),score);
const winners = results.winners;
delete results.winners;
results.winners_sha256 = crypto.createHash('sha256').update(Buffer.from(winners)).digest('hex');
console.log(JSON.stringify({proof_git:blob,...results}, null, 2));
