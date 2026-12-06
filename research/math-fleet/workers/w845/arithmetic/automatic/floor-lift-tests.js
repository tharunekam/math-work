'use strict';
const {ordinary,unsignedParity,firstSign,floorMachine}=require('./floor-lift.js');
const fs=require('fs');
const check=(c,m)=>{if(!c)throw Error(m);};
function product(row,N){
 let a=Array(N+1).fill(0n);a[0]=1n;
 for(let k=1;k<=9;k++){
   const b=Array(N+1).fill(0n);
   for(let j=0;j*k<=N;j++){const s=BigInt(row(k,j));
     for(let n=k*j;n<=N;n++)b[n]+=s*a[n-k*j];}
   a=b;
 }
 return a;
}
const record=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const N=record.unshifted_through, tt=ordinary();
const rows=record.rows.map(s=>[1,...Array.from(s,c=>c==='+'?1:-1)]);
const row=(k,j)=>rows[k-1][j];
const c=product(row,N).map(Number);
const targetSign=n=>c[n]||1;
for(let n=0;n<=N;n++){
 check(unsignedParity(n)===Math.abs(c[n]),'seed support');
 check(firstSign(n,row,targetSign)===row(1,n),'first-row reconstruction');
}
const high=n=>{let t=0;for(;n;n>>>=1)t^=n&1;return t?-1:1;};
const rs=(k,j)=>k===3?high(j):high(j&(j>>>1))*(k%2&&j%2?-1:1);
const gt=n=>high(n)*high((n+3)>>2)*high(0);
const fixed=n=>n===0?1:gt(n);
const v=product((k,j)=>k===1?firstSign(j,rs,fixed):rs(k,j),280);
for(let n=0;n<v.length;n++)check((v[n]-BigInt(unsignedParity(n)*fixed(n)))%4n===0n,'random signed residue');
const tm={start:0,terminal:[1],digits:[[[0,1],[0,-1]]]};
const sizes=[];
for(let k=2;k<=9;k++){
 const a=floorMachine(tm,k,2);sizes.push(a.value.length);
 for(let n=0;n<4096;n++){
   let q=a.start;
   for(let y=n;y;y>>>=1)q=a.next[q][y&1];
   check(a.value[q]===high(Math.floor(n/k)),'digit floor');
 }
}
console.log(JSON.stringify({direct_seed_through:N,all_n_mod4_period_verified:20160,
 parity_and_baseline_period:tt.period,ones_in_period:{parity:tt.parity.reduce((a,b)=>a+b,0),
 baseline:tt.baseline.reduce((a,b)=>a+b,0)},taps:tt.taps,independent_nonperiodic_tests:v.length,
 floor_machine_sizes:sizes,each_floor_checked_through:4095},null,2));