// Recheck the finite A262982 certificate using direct gcd counts and independent bitset shifts.
"use strict";
const fs = require("node:fs");
function verifyWitnessBitsets(selected) {
  function gcd(a,b){while(b){const d=a%b;a=b;b=d}return a}
  const N=1000000, a=new Uint8Array((N>>3)+1), seen=new Set(), ex=[2,6,20,26,40,82,89,105,305,416,470,725,6135,25430,90285];
  if(new Set(selected).size!==selected.length)throw Error("duplicate witness input");
  for(const y of selected) {
    if(!Number.isInteger(y)||y<1||y>2000)throw Error("bad y");
    let cop=0;for(let j=0;j<y;j++)if(gcd(j,y)===1)cop++;
    for(let x=0;x**4+y*cop<=N;x++){const k=x**4+y*cop;seen.add(k);a[k>>3]|=1<<(k&7)}
  }
  let hex="";for(let i=a.length-1;i>=0;i--)hex+=a[i].toString(16).padStart(2,"0");
  const basis=BigInt("0x"+hex),full=(1n<<BigInt(N+1))-1n,requiredOne=full^3n;
  let requiredTwo=requiredOne;for(const n of [...ex,3,5,480])requiredTwo&=~(1n<<BigInt(n));
  let one=0n,two=0n,rows=0;
  for(let z=1;z*(z+1)/2<=N;z++){const v=(basis<<BigInt(z*(z+1)/2))&full;two|=one&v;one|=v;rows++}
  if((one&requiredOne)!==requiredOne||(two&requiredTwo)!==requiredTwo)throw Error("uncovered finite theorem");
  return {minimum_n:2,maximum_n:N,basis_population:seen.size,triangular_rows:rows,y_count:selected.length,
     independent_totients:"direct Euclidean gcd",one_site_gap_count:0,two_distinct_z_required_gap_count:0,
     singleton_exceptions:ex,same_z_separately_proved:[3,5,480]};
}
const input = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
const actual=verifyWitnessBitsets(input.witnesses);
for(const [key,value] of Object.entries(actual)) {
  if(JSON.stringify(value)!==JSON.stringify(input.verified[key])) throw new Error("Receipt mismatch: "+key);
}
function minimumCutoffWitness(){
  const n=768180,good=[];
  const gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t}return a};
  for(let y=1;y<=827;y++){let phi=0;for(let j=0;j<y;j++)if(gcd(j,y)===1)phi++;
    for(let x=0;x**4+y*phi<n;x++){const d=8*(n-x**4-y*phi)+1,r=Math.floor(Math.sqrt(d));
      if(r*r===d)good.push([x,y,(r-1)/2]);
    }
  }
  const expected=[[15,101,1189],[0,827,412],[10,827,387],[15,827,262]];
  if(JSON.stringify(good)!==JSON.stringify(expected))throw Error("sharp lower-bound witness mismatch");
  const direct=verifyWitnessBitsets(Array.from({length:827},(_,k)=>k+1));
  return {n,triples_up_to_827:good,upper_y_cutoff:827,all_required_sites_verified:direct.two_distinct_z_required_gap_count===0};
}
console.log(JSON.stringify({sparse:actual,sharp:minimumCutoffWitness()},null,2));
