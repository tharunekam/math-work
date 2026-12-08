'use strict';
function reduce(a,m){return (a%m+m)%m;}
function cubicMul(v,w,m){const [a,b,c]=v,[d,e,f]=w;
 const z=[a*d+18n*(b*f+c*e),a*e+b*d-3n*(b*f+c*e)+18n*c*f,a*f+b*e+c*d-3n*c*f];
 return m?z.map(x=>reduce(x,m)):z;}
function pow(x,n,m){let z=[1n,0n,0n];for(;n;n>>=1n){if(n&1n)z=cubicMul(z,x,m);x=cubicMul(x,x,m);}return z;}
function norm2(x){return x[0]**2n-82n*x[1]**2n;}
function qmul(x,y){return [x[0]*y[0]+82n*x[1]*y[1],x[0]*y[1]+x[1]*y[0]];}
function qabs(x){return x<0n?-x:x;}
function verify(){
 const e=[9n,1n],iv=[-9n,1n],units=[[-71n,7n,11n],[9577n,2675n,1193n]];
 if(String(cubicMul(...units))!=='1,0,0'||String(qmul(e,iv))!=='1,0')throw Error('wrong reciprocal pair');
 const residues=[],exponents=[];
 for(const [j,u] of units.entries()){
  const z=Array.from({length:24},(_,i)=>pow(u,BigInt(i),29n)[2]).map(Number);
  if(z[0]||z.slice(1).includes(0))throw Error('incomplete residue exclusion');residues.push(z);
  const seed=pow(u,24n,841n),sign=j?-7n:7n;
  if(seed[2]!==reduce(29n*sign,841n))throw Error('initial 29-adic digit');
  for(let k=0;k<=96;k++){const pi=29n**BigInt(k+1),mod=pi*29n;
   for(const cof of [1n,2n,7n,28n,30n]){const n=24n*(pi/29n)*cof,y=pow(u,n,mod);
    if(y[2]!==reduce(sign*cof,29n)*pi)throw Error('valuation mismatch');}}
  exponents.push({unit:j?'large':'small',mod841:seed.map(Number),checks:97*5});
 }
 let finitePell=0,descentSteps=0,heightSamples=0;
 function shrink(x){
   const n=norm2(x);if(qabs(n)!==1n)throw Error('not a unit');
   let steps=0;while(x[1]){const p=qmul(x,e),q=qmul(x,iv),old=qabs(x[1]);
    if(qabs(p[1])<old)x=p;else if(qabs(q[1])<old)x=q;else throw Error('height did not fall');steps++;}
   if(qabs(x[0])!==1n)throw Error('nonunit at zero');return steps;
 }
 for(let b=-100000;b<=100000;b++)for(const n of [-1,1]){
  const val=82*b*b+n;if(val<0)continue;const a=Math.round(Math.sqrt(val));
  if(a*a===val)for(const x of new Set([a,-a])){finitePell++;descentSteps+=shrink([BigInt(x),BigInt(b)]);}
 }
 for(const multiplier of [e,iv]){let x=[1n,0n];for(let j=0;j<=120;j++){
  for(const s of [1n,-1n]){const h=shrink(x.map(z=>s*z));if(h!==j)throw Error('Pell word length');heightSamples++;}x=qmul(x,multiplier);}}
 let signedReductions=0,oneSolutions=0;
 for(let a=-30;a<=30;a++)for(let b=-30;b<=30;b++)for(const sign of [1,-1]){
  const u=a+sign*9*b,v=sign*b,Q=qmul(qmul(qmul([BigInt(a),BigInt(b)],[BigInt(a),BigInt(b)]),[BigInt(a),BigInt(b)]),sign===1?e:iv);
  if(BigInt(u**3+3*u*v*v-18*v**3)!==Q[1])throw Error('Thue transform mismatch');
  signedReductions++;if(Q[1]===1n){oneSolutions++;if(a!==1||b!==0)throw Error('unexpected small solution');}
 }
 return {mod29QuadraticCoordinates:residues,valuationChecks:exponents,checkedMultipliers:[1,2,7,28,30],highestExponentOf29:96,finitePellUpper:100000,finitePellUnits:finitePell,finitePellDescentSteps:descentSteps,purePellUnitSamples:heightSamples,signedThueComparisons:signedReductions,survivingSignedRepresentatives:oneSolutions};
}
if(typeof module!=="undefined" && require.main===module)console.log(JSON.stringify(verify(),null,2));