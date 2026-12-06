import assert from 'node:assert/strict';

const representatives=[[6,10,{"1":7,"2":0,"5":28,"6":252,"7":60,"8":316,"9":4092,"10":2044,"11":10236}],[7,106,{"1":28,"2":0,"5":37,"6":549,"7":19,"8":229,"9":1171,"10":4389,"11":7315}],[8,42,{"1":19,"2":0}]];
const update=(n,b)=>(n>>1n)^(n|((n<<1n)|BigInt(b)));
const origin=80n, bit=(n,j)=>Number((n>>BigInt(j))&1n);
function physicalSeed(n,e){
  let row=(1n|(BigInt(e)<<1n))<<origin, i=1n;
  while(n){if(n&1n) row|=1n<<(origin-i);n>>=1n;i++;}
  return row;
}
const full=n=>(n<<1n)^(n|(n>>1n));
function order(n){if(n<0n)n=-n;if(n===0n)throw Error('zero valuation');let k=0;while((n&1n)===0n){k++;n>>=1n;}return k;}
let cases=0,predictions=0,steps=0,maximum=0,westComparisons=0;
const possible={};
for(const [r,base,certs] of representatives){
  possible[r]=new Set();
  for(let q=0;q<256;q++){
    for(const [dist,e] of Object.entries(certs)){
      const distance=Number(dist), cut=distance-1;
      let n=(BigInt(q)<<BigInt(r))+BigInt(base), row=physicalSeed(n,e);
      for(let t=0;t<r;t++){assert.equal(bit(row,origin),1);row=full(row);n=update(n,1);steps++;}
      assert.equal(bit(row,origin),0);
      for(let j=0;j<48;j++){assert.equal(bit(row,origin-1n-BigInt(j)),bit(n,j));westComparisons++;}
      let away=1;while(away<=11&&bit(row,origin+BigInt(away))===0)away++;
      assert.equal(away,distance);
      const signed=(-2n)**BigInt(distance), scalar=1+order(3n*n-signed/2n);
      let autonomous=n, t=0;
      for(;t<60;t++){
        assert.equal(bit(row,origin),0);
        const east=Number(t>=cut);assert.equal(bit(row,origin+1n),east);
        const western=bit(autonomous,0);
        assert.equal(bit(row,origin-1n),western);
        row=full(row);steps++;predictions++;
        if(western!==east){assert.equal(bit(row,origin),1);break;}
        autonomous=update(autonomous,0);
      }
      assert.ok(t<60);assert.equal(t+1,scalar);
      maximum=Math.max(maximum,t+1);possible[r].add(t+1);cases++;
    }
  }
}
console.log(JSON.stringify({cases,steps,predictions,westComparisons,maximum,
  observedDurations:Object.fromEntries(Object.entries(possible).map(([r,s])=>[r,[...s].sort((a,b)=>a-b)]))},null,2));
