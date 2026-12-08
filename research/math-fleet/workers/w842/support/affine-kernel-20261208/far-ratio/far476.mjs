// Sixteen occupancy classes for the balanced four-role Erickson construction.
// Scalar coefficient algorithms follow W842 balanced-slots-512.mjs.
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
// The default reproduces the original 917-row certificate.
const profiles = {
  "476": { ratio: 476, extra: 80, tilt: 96, firstS: 76, lastS: 992, samples: [76, 400, 992] },
  "453": { ratio: 453, extra: 74, tilt: 95, firstS: 86, lastS: 362, samples: [86, 224, 360, 362] }
};
const requested = process.argv[2] ?? "476";
assert.ok(process.argv.length <= 3 && Object.hasOwn(profiles, requested), "usage: node far476.mjs [453|476]");
const { ratio, extra, tilt, firstS, lastS, samples } = profiles[requested];
const period = 16;

const chooseSix = [1n, 6n, 15n, 20n, 15n, 6n, 1n];
const chooseSeven = [1n, 7n, 21n, 35n, 35n, 21n, 7n, 1n];

function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b];
  return a;
}

function minimumOrder(S) {
  const cap = ratio * ((S - 2) * (S - 3) / 2 + 3);
  const threshold = q => (4 * q - 1) * (4 * q - 2) / 2 + 2;
  let q = Math.floor(Math.sqrt(2 * cap) / 4);
  while (threshold(q + 1) < cap) q++;
  while (threshold(q) >= cap) q--;
  assert.ok(threshold(q) < cap && threshold(q + 1) >= cap);
  return q;
}

// Return n! times the degree-n coefficient of the occupancy polynomial
// evaluated at QX. A nonempty selection at a label carries weight P/Q.
function mixedRecurrence(n, q, P, Q) {
  function scaledLabel(choices) {
    return choices.map((count, j) => j === 0 ? 1n : count * P * Q ** BigInt(j - 1));
  }
  const six = scaledLabel(chooseSix), seven = scaledLabel(chooseSeven);
  const product = Array(14).fill(0n), derivative = Array(14).fill(0n);
  for (let i = 0; i < six.length; i++) {
    for (let j = 0; j < seven.length; j++) {
      const value = six[i] * seven[j];
      product[i + j] += value;
      derivative[i + j] += BigInt((q - extra) * i + extra * j) * value;
    }
  }
  const coefficients = [1n];
  for (let k = 1; k <= n; k++) {
    let sum = 0n, falling = 1n;
    for (let j = 1; j <= Math.min(13, k); j++) {
      sum += (derivative[j] - BigInt(k - j) * product[j]) * falling * coefficients[k - j];
      falling *= BigInt(k - j);
    }
    coefficients.push(sum);
  }
  return coefficients[n];
}

// A separate product expansion computes the two label populations first.
function convolvedRecurrence(n, q, P, Q) {
  function population(choices, copies) {
    const degree = choices.length - 1, coefficients = [1n];
    for (let k = 1; k <= Math.min(n, degree * copies); k++) {
      let sum = 0n, factor = 1n;
      for (let j = 1; j <= Math.min(degree, k); j++) {
        sum += BigInt((copies + 1) * j - k) * choices[j] * factor * coefficients[k - j];
        factor *= BigInt(k - j) * Q;
      }
      coefficients.push(P * sum);
    }
    return coefficients;
  }
  const six = population(chooseSix, q - extra), seven = population(chooseSeven, extra);
  let sum = 0n, choose = 1n;
  for (let j = 0; j < seven.length; j++) {
    sum += choose * (six[n - j] ?? 0n) * seven[j];
    choose = choose * BigInt(n - j) / BigInt(j + 1);
  }
  return sum;
}


function byResidue(r,q,P,Q,extra,period){
 const six=[1n,6n,15n,20n,15n,6n,1n],seven=[1n,7n,21n,35n,35n,21n,7n,1n];
 function scaled(arr){return arr.map((a,i)=>i?a*P*Q**BigInt(i-1):1n)}
 const a=scaled(six),b=scaled(seven);
 const den=Array.from({length:14},()=>[0n,0n,0n]),num=Array.from({length:14},()=>[0n,0n,0n]);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++){
   const d=i+j,z=Number(i>0)+Number(j>0),v=a[i]*b[j];
   den[d][z]+=v;
   num[d][z]+=BigInt((q-extra)*i+extra*j)*v;
 }
 const one=Array(period).fill(0n);one[0]=1n;
 const coeff=Array(14);coeff[0]=one;
 for(let n=1;n<=r;n++){
   const out=Array(period).fill(0n);
   let fall=1n;
   for(let j=1;j<=Math.min(13,n);j++){
     for(let z=1;z<=2;z++){
       const factor=(num[j][z]-BigInt(n-j)*den[j][z])*fall;
       if(!factor)continue;
       for(let t=0;t<period;t++)out[(t+z)%period]+=factor*coeff[(n-j)%14][t];
     }
     fall*=BigInt(n-j);
   }
   coeff[n%14]=out;
 }
 return coeff[r%14];
}
function cyclicProduct(a,b){
 const n=a.length, out=Array(n).fill(0n);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)out[(i+j)%n]+=a[i]*b[j];
 return out;
}

// Evaluate the six-slot and seven-slot populations separately and convolve.
// Each occupied label advances the residue by one in this calculation.
function separateResidues(r,q,P,Q) {
  function population(counts,copies) {
    const d=counts.length-1;
    const one=Array(period).fill(0n);
    one[0]=1n;
    const coeff=[one];
    for(let n=1;n<=Math.min(r,d*copies);n++) {
      const out=Array(period).fill(0n);
      let scale=P;
      for(let j=1;j<=Math.min(n,d);j++) {
        const factor=BigInt((copies+1)*j-n)*counts[j]*scale;
        for(let t=0;t<period;t++)
          out[(t+1)%period]+=factor*coeff[n-j][t];
        scale*=BigInt(n-j)*Q;
      }
      coeff.push(out);
    }
    return coeff;
  }
  const six=population(chooseSix,q-extra), seven=population(chooseSeven,extra);
  const out=Array(period).fill(0n);
  let choose=1n;
  for(let j=0;j<seven.length;j++){
    if(six[r-j]){
      const z=cyclicProduct(six[r-j],seven[j]);
      for(let t=0;t<period;t++) out[t]+=choose*z[t];
    }
    choose=choose*BigInt(r-j)/BigInt(j+1);
  }
  return out;
}

function check(S) {
  const q=minimumOrder(S), r=Math.ceil(S/2), M=6*q+extra;
  assert.ok(q>extra+r && 3*q>10*extra+9*r);
  let P=BigInt(tilt)*15625n*BigInt(S), Q=100n*102024n*BigInt(4*q-S);
  const divisor=gcd(P,Q); P/=divisor; Q/=divisor;
  assert.ok(0n<P && P<Q);
  const roles=byResidue(r,q,P,Q,extra,period);
  assert.ok(roles.every(x=>x>=0n));
  const total=roles.reduce((a,b)=>a+b);
  assert.equal(total,convolvedRecurrence(r,q,P,Q));
  assert.equal(total,mixedRecurrence(r,q,P,Q));
  const alternating=roles.reduce((a,b,j)=>a+(j%2?-b:b),0n);
  assert.equal(alternating,mixedRecurrence(r,q,-P,Q));
  if(samples.includes(S)) assert.deepEqual(roles,separateResidues(r,q,P,Q));
  const two=cyclicProduct(roles,roles),four=cyclicProduct(two,two);
  assert.equal(four.reduce((a,b)=>a+b),total**4n);
  let denseNum=0n;
  for(let j=0;j<period;j++){
    const delta=(S-j)%period;
    denseNum+=four[j]*P**BigInt(delta)*Q**BigInt(period-1-delta);
  }
  let factorial=1n,falling=1n;
  for(let j=0;j<r;j++) {factorial*=BigInt(j+1);falling*=BigInt(M-j);}
  const denseDen=Q**BigInt(period-1)*factorial*falling**3n*P**BigInt(S)*Q**BigInt(4*r-S);
  const pairNum=2n*BigInt(30*q+12*extra)**2n, pairDen=BigInt(M)*BigInt(M-1);
  const denominator=denseDen*pairDen;
  const slack=BigInt(extra+2)*denominator-denseNum*pairDen-pairNum*denseDen;
  assert.ok(slack>0n,`obstruction budget at S=${S}`);
  return {q,roles,slack:Number(1000000n*slack/denominator)};
}
const summary=[], hash=createHash("sha256");
let minimumAt=0,minimumSlack=Infinity;
for(let S=firstS;S<=lastS;++S) {
  const v=check(S);
  summary.push([S,v.q,v.slack]);
  hash.update(`${S},${v.q},${v.roles.join(",")}\n`);
  if(v.slack<minimumSlack){minimumSlack=v.slack;minimumAt=S;}
}
console.log(JSON.stringify({ratio,extra,period,firstS,lastS,count:summary.length,
  minimumSlackMillionths:minimumSlack,minimumAt,residueVectorSha256:hash.digest("hex"),
  rowsSha256:createHash("sha256").update(JSON.stringify(summary)).digest("hex")},null,2));
