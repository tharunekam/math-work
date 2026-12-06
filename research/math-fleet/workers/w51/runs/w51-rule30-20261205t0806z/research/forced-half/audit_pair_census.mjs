import assert from 'node:assert/strict';

function budget(p,K){
  const m=Math.floor(K/p), r=K%p;
  return ((1n<<BigInt(m+1))+1n)**BigInt(r)*((1n<<BigInt(m))+1n)**BigInt(p-r)-(1n<<BigInt(K));
}
function first(p,z,n,K){
  for(let t=0;t<K;t++){
    const b=(z>>(t%p))&1, next=(z>>((t+1)%p))&1;
    if(b && (n&1)===next)return t;
    n=(n>>>1)^(n|((n<<1)|b));
  }
  return -1;
}
let exactTables=0,actualPairs=0,legalPairs=0,independentCodes=0,unionSamples=0;
for(let K=0;K<=12;K++){
  const union=new Set();
  for(let p=1;p<=7;p++){
    let legal=0,byCode=0;
    for(let z=1;z<2**p;z++){
      let white=0;
      for(let t=0;t<K;t++)white+=1-((z>>(t%p))&1);
      byCode+=2**white;
      let seen=0;
      for(let n=0;n<2**K;n++){
        if(first(p,z,n,K)<0){legal++;seen++;union.add(n);}
        actualPairs++;
      }
      assert.equal(seen,2**white);
      independentCodes++;
    }
    assert.equal(BigInt(legal),budget(p,K));
    assert.equal(byCode,legal);
    legalPairs+=legal;exactTables++;
  }
  unionSamples+=union.size;
}
const bounds=[];
for(const [K,P] of [[128,16],[256,24],[512,32],[1024,55],[1024,64],[2048,100]]){
  const total=1n<<BigInt(K);let exceptions=0n;
  for(let p=1;p<=P;p++)exceptions+=budget(p,K);
  bounds.push({K,P,unionUpperNumerator:exceptions.toString(),denominator:total.toString(),exceptionsPerMillionCeiling:Number((1000000n*exceptions+total-1n)/total)});
}
assert.equal(bounds[2].exceptionsPerMillionCeiling,1424);
let generalBounds=0,dyadicWindows=0;
for(let K=0;K<=185;K++){
  let total=0n;
  for(let P=1;P<=48;P++){
    total+=budget(P,K);
    const m=Math.floor(K/P),B=1n<<BigInt(m);
    if(BigInt(P)<=B){
      assert.equal((B-BigInt(P))*total<=BigInt(P*P)*(1n<<BigInt(K)),true);
      generalBounds++;
    }
  }
}
for(let s=0;s<=8;s++)for(let c=0;c<=14;c++){
  const P=2**s;
  for(const extra of [0,1,17]){
    const K=P*(2*s+c+1)+extra;
    let count=0n;
    for(let p=1;p<=P;p++)count+=budget(p,K);
    assert.equal((1n<<BigInt(c))*count<=1n<<BigInt(K),true);
    dyadicWindows++;
  }
}
console.log(JSON.stringify({generalBounds,dyadicWindows,exactTables,actualPairs,legalPairs,independentCodes,unionSamples,bounds},null,2));
