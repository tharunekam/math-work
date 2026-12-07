"use strict";

const r=4222483867n,R=4n*r,N=216n*r;
const basisM=[342n,5208n,618n,11742n,12696n,15000n];
const mod=(a,m)=>(a%m+m)%m;
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function fraction(n,d){const g=gcd(n,d);return [n/g,d/g];}
function productEta(x,y){
  const z=[0n,0n,0n,0n,0n];
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)z[i+j]+=x[i]*y[j];
  return [z[0]+R*z[3],z[1]+R*z[4],z[2]];
}
function mulUnit(x,y){
  const [a,b,c]=x,[A,B,C]=y;
  return [mod(a*A+2*(b*C+c*B),8),mod(a*B+b*A+2*c*C,4),mod(a*C+b*B+c*A,4)];
}
const units=[];
for(let a=1;a<8;a+=2)for(let b=0;b<4;b++)for(let c=0;c<4;c++)units.push([a,b,c]);
const squares=[...new Map(units.map(x=>{const s=mulUnit(x,x);return [s.join(","),s];})).values()];
function canonical(u){return squares.map(s=>mulUnit(s,u).join(",")).sort()[0];}
const identity=canonical([1,0,0]),nontrivial=canonical([1,2,0]);
if(identity===nontrivial||squares.length!==4)throw Error("square subgroup");
function classifyPi(input){
  let [a,b,c]=input;
  if(a===0n&&b===0n&&c===0n)throw Error("zero");
  let valuation=0;
  // Multiply by the square r^2 after dividing by pi, keeping integral coefficients.
  while(a%2n===0n){[a,b,c]=[r*r*b,r*r*c,a/2n];valuation++;}
  const unit=[Number(mod(a,8n)),Number(mod(b,4n)),Number(mod(c,4n))];
  return {valuation,unit,unitClass:canonical(unit)};
}
function classifyEta([a,b,c]){
  // eta=pi^2/r and eta^2=2*pi. Multiplying by r^2 leaves its square class unchanged.
  return classifyPi([r*r*a,2n*r*r*c,r*b]);
}
function uClass(m,a,b){
  const [n,d]=fraction(12n*N*a**3n,m*b**3n);
  return classifyPi([n*d,-216n*d*d,0n]); // d^2 (U-beta)
}
function run(archivedProducts){
  const basis=basisM.map(m=>{const [u,d]=fraction(12n*N,m);return [u,0n,-108n*d];});
  const rows=[];
  for(let mask=0;mask<64;mask++){
    let x=[1n,0n,0n];
    for(let i=0;i<6;i++)if(mask&(1<<i))x=productEta(x,basis[i]);
    if(archivedProducts&&JSON.stringify([mask,...x.map(String)])!==JSON.stringify(archivedProducts[mask]))
      throw Error("archived Kummer representative mismatch");
    const a=classifyEta(x);
    const chi=[0,1,3,4,5].reduce((bit,i)=>bit^((mask>>i)&1),0);
    if(a.valuation%2||a.unitClass!==(chi?nontrivial:identity))throw Error("class formula");
    rows.push([mask,chi,a.valuation,a.unit.join(",")]);
  }
  const controls=[];
  for(const [m,v0,v1] of [[342n,[3n,1n],[1n,1n]],[5208n,[1n,4n],[1n,1n]],[N,[3n,4n],[3n,1n]]]){
    const tested=[v0,v1].map(([a,b],chi)=>{
      const t=uClass(m,a,b);
      if(t.valuation%2||t.unitClass!==(chi?nontrivial:identity))throw Error("local witness");
      return [a+"/"+b,chi,t.valuation,t.unit.join(",")];
    });
    controls.push({m:String(m),tested,numberOfSolubleMasks:64});
  }
  return {r:String(r),R:String(R),N:String(N),basisM:basisM.map(String),
    squareResidues:squares,canonicalIdentity:identity,canonicalNontrivial:nontrivial,
    masksPerLocalClass:[rows.filter(x=>x[1]===0).length,rows.filter(x=>x[1]===1).length],
    allMaskChecks:rows,localSolubilityWitnesses:controls};
}
const fs=require("node:fs");
const archive=process.argv[2]?JSON.parse(fs.readFileSync(process.argv[2],"utf8")).kummerRepresentatives:null;
console.log(JSON.stringify(run(archive),null,2));
