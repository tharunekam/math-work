// Node 20+. Direct singleton evolution in physical coordinates with bit i=t+z.
import assert from "node:assert/strict";
const limit=524288;
const owners=new Int32Array(limit);
owners.fill(-1);
const hist=[];
const first=[];
const records=[];
let previousD=0,previousK=0,previousWhite=0,localChecks=0,maxDistance=0;
let row=1n,white=0,weight=0,maximum=0,capped=0;
for (let a=0; a<limit; a++) {
  const black=(z)=>{
    const i=a+z;
    return i>=0 && i<=2*a && ((row>>BigInt(i))&1n)===1n;
  };
  let d=0;
  while (!black(-d) && !black(d)) d++;
  if (a>0) {
    assert.equal(d+previousWhite,previousD+previousK);
    assert(!(previousD>1 && previousK>0));
    localChecks++;
  }
  maxDistance=Math.max(maxDistance,d);
  const center=black(0);
  assert.equal(owners[a]>=0,!center);
  if (!center) white++;
  // Calculate independently from the lengths of the initial left/right black runs.
  let left=0,right=0;
  while (black(-1-left)) left++;
  while (black(-1+right)) right++;
  const fromRuns=left===0?0:Math.min(left,right-1+Number(black(right)));
  let k=0;
  for (let h=1;;h++) {
    let core=true;
    for (let z=-h; z<=h-2; z++) if (!black(z)) {core=false;break;}
    if (!(core && (black(h-1)||black(h)))) break;
    k=h;
    if (a+h<limit) {
      assert.equal(owners[a+h],-1);
      owners[a+h]=a;
      capped++;
    }
  }
  assert.equal(k,fromRuns);
  hist[k]=(hist[k]??0)+1;
  first[k]??=a;
  if (k>maximum) {maximum=k;records.push({a,k});}
  weight+=k;
  previousD=d;previousK=k;previousWhite=Number(!center);
  row=(row<<2n)^((row<<1n)|row);
}
assert.equal(capped,white);
let endpointD=0;
const endpointBlack=z=>((row>>BigInt(limit+z))&1n)===1n;
while (!endpointBlack(-endpointD) && !endpointBlack(endpointD)) endpointD++;
assert.equal(endpointD+previousWhite,previousD+previousK);
localChecks++;
assert.equal(weight,white+endpointD);
const summary={ages:limit,white,black:limit-white,sourceWeight:weight,clippedWeight:capped,
  lastOvershoot:weight-capped,endpointD,localChecks,maxDistance,maxRadius:maximum,exactSourceHistogram:hist,
  firstSourceAtRadius:first,records};
console.log(JSON.stringify(summary,null,2));
