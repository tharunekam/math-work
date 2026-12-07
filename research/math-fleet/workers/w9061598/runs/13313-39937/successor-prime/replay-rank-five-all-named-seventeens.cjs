"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {makeWideTail,lowerForPrefix}=require("./wide-fixed-rank-tail.cjs");
const {extended,seed}=require("./replay-rank-five-2p50.cjs");
const read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
function uncorrected(row) {let a=4194304n,b=4196191n;for(const v of row){const q=BigInt(v);a*=q+1n;b*=q}return a>=b}
function structural17(f17,cuts,makeWideTail,lowerForPrefix){
 const m=makeWideTail({rank:5,minRRoot:2**52}),scale=10n**26n, minUnknown=1n<<54n;
 const known16=f17.survivors.filter(x=>x.length===16).map(x=>x.map(String)),late=[];
 const rejected=[],unassigned=[];
 for(const case15 of cuts){
   const row=case15.row,low=[(1n<<50n)-1n,BigInt(row.at(-1))+1n].reduce((a,b)=>a>b?a:b),high=(1n<<BigInt(case15.cut))-2n,required=BigInt(case15.lower);
   const next=[];
   for(const q of m.candidates(row,low,high)){
     if(m.bound(row,q).upper<required)break;
     const extended=[...row,String(q)];if(uncorrected(extended)){rejected.push([case15.i,String(q)]);continue;}
     next.push(String(q));known16.push(extended);
   }
   late.push({i:case15.i,candidates:next});
   if(case15.cut>54)unassigned.push(case15);
 }
 function force(row,lower,newTip){
   let power=56,upper=0n;
   for(;power<=85;power++){
     const t=(1n<<BigInt(power))-1n;upper=m.bound(row,t).upper;
     if(newTip)upper+=(scale*(2n*t-1n)+t*(t-1n)-1n)/(t*(t-1n));
     if(upper<lower)break;
   }
   return {power,lower:String(lower),upper:String(upper)};
 }
 const ordinary=[];let unresolved=0;
 for(const [i,row] of known16.entries()){
   let lower;try{lower=lowerForPrefix(row,5)}catch{unresolved++;continue}
   ordinary.push({i,...force(row,lower,false)});
 }
 const unknown=unassigned.map(c=>{
   const lower=lowerForPrefix([...c.row,String(minUnknown)],5);
   return {i:c.i,...force(c.row,lower,true)};
 });
 return {known16,late,rejected,ordinary,unresolved,unknown};
}

function namedSeventeen(structure,makeWideTail,lowerForPrefix,uncorrected){
 const model=makeWideTail({rank:5,minRRoot:2**52}),threshold=(1n<<54n)-1n,all=[],unknown=[],rows=[];
 for(const [i,row] of structure.known16.entries()){
   const lower=lowerForPrefix(row,5),limit=(1n<<BigInt(structure.ordinary[i].power))-2n;
   const start=[(1n<<50n)-1n,BigInt(row[row.length-1])+1n].reduce((a,b)=>a>b?a:b);
   const at=model.bound(row,threshold).upper;
   if(at>=lower)unknown.push({i,lower:String(lower),at54:String(at)});
   const next=[];
   for(const q of model.candidates(row,start,limit)){
     if(model.bound(row,q).upper<lower)break;
     const extended=[...row,String(q)];if(uncorrected(extended))continue;
     next.push(String(q));all.push(extended);
   }
   rows.push({i,next});
 }
 return {all,rows,unknown};
}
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

const early=extended.boundedExtension(seed.kept,17,2**50-1);
const structure=structural17(early,read("rank-five-sixteen-low.json").rankFiveSixteenCuts,makeWideTail,lowerForPrefix);
const late=namedSeventeen(structure,makeWideTail,lowerForPrefix,uncorrected);
const all=regularProfile([...early.fullRows,...late.all],read("rank-five-2p50.json"));
const actual={lateSeventeens:late.rows,possibleUnknown:late.unknown,pool:all};
assert.deepEqual(JSON.parse(JSON.stringify(actual)),read("rank-five-all-named-seventeens.json"));
assert.equal(all.maximum.sum+5+9-1+22+26+438+490,1809);
console.log(all.fullRows,"fully named rank-five rows exclude support 41;",late.unknown.length,"known prefixes may still involve r at the seventeenth prime.");
