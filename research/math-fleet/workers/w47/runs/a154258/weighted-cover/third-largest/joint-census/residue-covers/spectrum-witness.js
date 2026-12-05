#!/usr/bin/env node
"use strict";

// Enumerate the proved joint spectrum. Emit a concrete exact partition for one
// period with --witness M, or a complete spectrum with --budget k.
function prime(n) {
  if (n<2) return false;
  for (let d=2;d*d<=n;d++) if(n%d===0)return false;
  return true;
}
function gcd(a,b){while(b!==0n)[a,b]=[b,a%b];return a;}
function oddFactors(n) {
  const out=[];
  for(let p=3n;p*p<=n;p+=2n)while(n%p===0n){out.push(p);n/=p;}
  if(n>1n)out.push(n);
  return out;
}
function construction(M) {
  if(M<1n)throw Error("positive joint period required");
  let odd=M, binary=0;
  while(odd%2n===0n){binary++;odd/=2n;}
  const primes=oddFactors(odd), groups=[];
  let L=1n;
  for(let i=1;i<binary;i++) {
    groups.push({r:2n*L,classes:[L]});
    L*=2n;
  }
  for(const p of primes) {
    // Every pair covers two distinct nonzero children of the residual class.
    for(let j=1n;j<p;j+=2n)
      groups.push({r:p*L,classes:[j*L,(j+1n)*L]});
    L*=p;
  }
  if(binary)groups.push({r:2n*L,classes:[0n,L]});
  else groups.push({r:L,classes:[0n]});
  const cost=BigInt(binary)+(binary?0n:1n)+primes.reduce((v,p)=>v+(p-1n)/2n,0n);
  if(BigInt(groups.length)!==cost)throw Error("weight mismatch");
  verify(M,groups);
  return groups;
}
function verify(M,groups){
  let total=0n,joint=1n;const aps=[];
  for(const {r,classes} of groups){
    if(r<1n||M%r!==0n||classes.length<1||classes.length>2)throw Error("invalid modulus or number of classes");
    joint=joint/gcd(joint,r)*r;
    for(const a of classes){
      if(a<0n||a>=r)throw Error("out-of-range residue");
      // Distinct cyclic congruences intersect iff their residues agree modulo gcd.
      for(const [s,b] of aps)if((a-b)%gcd(r,s)===0n)throw Error("overlap");
      aps.push([r,a]); total+=M/r;
    }
  }
  if(joint!==M||total!==M)throw Error("period or coverage mismatch");
}
function spectrum(k) {
  if(!Number.isSafeInteger(k)||k<1||k>30)throw Error("use a budget from 1 to 30");
  const primes=[];
  for(let p=3;p<=2*k+1;p+=2)if(prime(p))primes.push(p);
  const rows=new Set();
  function visit(index, n, left) {
    if(index===primes.length){rows.add(n);return;}
    const p=primes[index],cost=(p-1)/2;
    for(let j=0;j*cost<=left;j++) {visit(index+1,n,left-j*cost);n*=BigInt(p);}
  }
  visit(0,1n,k-1);
  for(let a=1;a<=k;a++)visit(0,2n**BigInt(a),k-a);
  const ordered=[...rows].sort((a,b)=>a<b?-1:a>b?1:0);
  if(ordered.at(-1)!==2n*3n**BigInt(k-1))throw Error("sharp maximum mismatch");
  return ordered;
}
if(typeof require==="function"&&require.main===module){
  const [mode,arg]=process.argv.slice(2);
  function output(value){process.stdout.write(JSON.stringify(value,(_,v)=>typeof v==="bigint"?v.toString():v)+"\n");}
  if(mode==="--witness") {const M=BigInt(arg);output({M,groups:construction(M)});}
  else if(mode==="--budget"){const k=Number(arg),periods=spectrum(k);output({k,count:periods.length,periods});}
  else if(mode==="--check"){
    const expected=[2,5,11,21,36,59,94,142,211,306,434,607,836,1133,1521,2019], rows=[];
    for(let k=1;k<=expected.length;k++){
      const ms=spectrum(k);
      if(ms.length!==expected[k-1])throw Error("count mismatch");
      for(const M of ms)construction(M);
      rows.push({k,realizable:ms.length,maximum:ms.at(-1)});
    }
    output({all_partitions_verified:true,budgets:rows});
  } else throw Error("use --witness M, --budget k, or --check");
}
