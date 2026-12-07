"use strict";
const data = require("./diagonals.json");
function pow(a,n,p) {
  let v=1n;
  while(n>0n){if(n%2n===1n)v=v*a%p; a=a*a%p; n/=2n;}
  return v;
}
function gcd(a,b){while(b!==0n)[a,b]=[b,a%b];return a}
function assert(ok,msg){if(!ok)throw Error(msg)}
function ratio(n,d){const g=gcd(n,d);return [n/g,d/g]}
function extension(primes, newA, newX, newM) {
  const old=data.fourth, base=BigInt(old.modulus);
  const oldPrimes=[5,7,17,37,1297,98801,...data.third.rows.map(row=>row[2]),...old.oddHalfRows.map(row=>row[2])];
  let oldPeriod=7n, A=base, [hit,total]=[52322012890415729n,80922110989356000n];
  for(const p of oldPrimes){const h=BigInt(p-1);oldPeriod=oldPeriod/gcd(oldPeriod,h)*h}
  for(const [p0,h0] of primes) {
    const p=BigInt(p0),h=BigInt(h0);
    assert(gcd(h,oldPeriod)===1n,"independence of new image order");
    assert(pow(2n,h,p)===1n && pow(3n,h,p)===1n && 2n%p!==1n,"nontrivial group of stated prime order");
    assert(newX%p===p-1n && newM%p===p-1n,"new root and phase");
    oldPeriod*=h; A*=p;
    [hit,total]=ratio(hit*h+(total-hit),total*h);
  }
  assert(newA===A && newX%base===BigInt(old.x) && newM%base===BigInt(old.m),"old CRT class");
  assert(pow(newX,7n,A)===newM && newX**7n>47n,"seventh power and properness");
  assert(3n*hit>2n*total,"above two-thirds");
  return [hit.toString(),total.toString()];
}
function finiteExample(){
  // All exponent pairs, including the initial seventh-power grid, on a period
  // divisible by 4, 6, 7, 12 and 16. This deliberately uses overlapping periods.
  const N=336, newPrimes=[13,17], oldPrimes=[5,7];
  function powers(a,p){let v=1,arr=[];for(let t=0;t<N;t++){arr.push(v);v=(v*a)%p}return arr}
  let bins={},initial=0;
  for(const p of [...oldPrimes,...newPrimes]){
    bins[p]={a:powers(2,p),b:powers(3,p),root:new Array(p)};
    for(let x=1;x<p;x++)bins[p].root[Number(pow(BigInt(x),7n,BigInt(p)))]=x;
  }
  const matrix=Array.from({length:13},()=>new Array(17).fill(0));
  for(let k=0;k<N;k++)for(let l=0;l<N;l++){
    if((k%7===0&&l%7===0)||oldPrimes.some(p=>(3*bins[p].a[k]*bins[p].b[l]+1)%p===0))continue;
    initial++;
    let required=newPrimes.map(p=>{
      const a=bins[p].a[k]*bins[p].b[l]%p;
      const m=p-Number(pow(BigInt(a),BigInt(p-2),BigInt(p)));
      return bins[p].root[m];
    });
    matrix[required[0]][required[1]]++;
  }
  let sumMiss=0,best=[null,null,initial];
  for(let x=1;x<13;x++)for(let y=1;y<17;y++){
    let left=0;
    for(let a=1;a<13;a++)for(let b=1;b<17;b++)if(a!==x&&b!==y)left+=matrix[a][b];
    sumMiss+=left;
    if(left<best[2])best=[x,y,left];
  }
  assert(sumMiss===initial*11*15,"exact averaged residual count");
  return {period:N,initialResidual:initial,phaseChoices:12*16,sumResidual:sumMiss,
    meanResidualFraction:[sumMiss,12*16],bestRoots:best.slice(0,2),bestResidual:best[2]};
}
const p23=extension([[23,11]],493267286698067308108345231618108472970370745722147085730n,
  444151922790631912068496170136935473572768369359623509507n,113856323738848410065653464759291797648058591912937363093n);
const p23p47=extension([[23,11],[47,23]],23183562474809163481092225886051098229607425048940913029310n,
  8336428509959708841802019876026671041098700300913976881187n,2580192757229184950607379622849834162499912320523672791743n);
console.log(JSON.stringify({p23,p23p47,finiteAveraging:finiteExample()},null,2));
