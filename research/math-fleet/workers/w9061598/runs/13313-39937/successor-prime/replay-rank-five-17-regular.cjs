"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const {extended,seed}=require("./replay-rank-five-2p50.cjs");
function quadraticTrace(t, e, modulus){
 let a=0n, b=1n;
 for(const bit of e.toString(2)){
   const aa=(a*a)%modulus, ab=(a*b)%modulus, bb=(b*b)%modulus;
   const c=(t*aa+2n*ab)%modulus,d=(bb-aa)%modulus;
   if(bit==="1"){a=(t*c+d)%modulus;b=-c}else{a=c;b=d}
 }
 return ((t*a+2n*b)%modulus+modulus)%modulus
}

function tracePair(t,e,n) {
  let x=2n,y=t;
  for (const bit of e.toString(2)) {
    const xy=(x*y-t)%n;
    if (bit==="0") { x=(x*x-2n)%n; y=xy; }
    else { x=xy; y=(y*y-2n)%n; }
  }
  return (x+n)%n;
}


function regularProfile(fullRows,basePool){
 const old=new Set(basePool.poolCertificate.union.map(String));
 const added=[...new Set(fullRows.flat().map(String))].filter(x=>!old.has(x)).map(BigInt).sort((a,b)=>a<b?-1:1);
 const pool=[...new Set([...old,...added.map(String)])].map(BigInt).sort((a,b)=>a<b?-1:1);
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
 const bits=n=>n.toString(2).length;
 const D=pool.reduce((a,b)=>a*b,1n), C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
 const exponent=added.reduce((a,b)=>a*b,1n)**51n, fixed=[];
 for(const {base,residue} of basePool.poolCertificate.rows){
   const n=(BigInt(base)**64n+1n)/2n;
   if(added[0]**51n<=n+1n)throw Error("small-prime power not covered");
   const a=tracePair(BigInt(residue),exponent,n),b=quadraticTrace(BigInt(residue),exponent,n);
   if(a!==b||gcd(n,a-2n)!==1n||gcd(D,n)!==1n)throw Error("fixed-layer obstruction failed");
   fixed.push({base,residue:String(a),gcd:"1"});
 }
 if(gcd(D,C)!==1n)throw Error("C shares a candidate");
 const variable=[];
 for(const [i,{base}] of basePool.variableGcd.variable.entries()){
   const b=BigInt(base);let terminal=b%D;for(let k=0;k<bits(D);k++)terminal=terminal*terminal%D;
   const terminalGcd=String(gcd(D,terminal-1n));if(terminalGcd!==["15","105"][i])throw Error("variable terminal");
   const small=[];
   for(let k=[3,9][i];;k++){
     const n=(b**(2n**BigInt(k))+3n)/4n;if(n>D){small.push({k,larger:true});break;}
     const h=gcd(D,n);if(n/h<=1n)throw Error("variable low obstruction");
     small.push({k,gcd:String(h),cofactorBits:bits(n/h)});
   }
   variable.push({base,terminalGcd,small});
 }
 let maximum={sum:0},vMax=0,hMax=0;
 for(const row of fullRows){
   const lows=[3,5,7,19,31,223,607,...row].map(BigInt);
   const valuation=lows.reduce((a,p)=>{let v=p+1n;while(v%2n===0n){a++;v/=2n}return a},0);
   const productBits=bits(lows.reduce((a,b)=>a*b,1n));vMax=Math.max(vMax,valuation);hMax=Math.max(hMax,productBits);
   if(valuation+productBits>maximum.sum)maximum={valuation,productBits,sum:valuation+productBits,row:Array.from(row)};
 }
 return {fullRows:fullRows.length,pool:pool.map(String),added:added.map(String),poolBits:bits(D),powerBits:bits(exponent),fixed,variable,Cgcd:"1",vMax,hMax,maximum};
}

const forest=extended.boundedExtension(seed.kept,17,2**50-1);
const actual=regularProfile(forest.fullRows,read("rank-five-2p50.json"));
const expected=read("rank-five-17-regular.json");
assert.deepEqual(actual,expected);
assert.equal(actual.maximum.sum+5+9-1+22+26+438+490,1801);
console.log(actual.fullRows,"rank-five rows force at least 43 primes; 2-adic valuation total at most 1801 for a putative 41.");
