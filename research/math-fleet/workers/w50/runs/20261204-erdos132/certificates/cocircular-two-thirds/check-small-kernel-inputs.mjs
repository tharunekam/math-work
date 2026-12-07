import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';

function exactOnePin(t,p) {
  function isPrime(n) {if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true;}
  if (!isPrime(p) || (p-1)%t !== 0) throw Error("invalid split prime");
  const mod=x=>{const r=x%p;return r<0?r+p:r;};
  function pow(a,b){let v=1;while(b){if(b&1)v=mod(v*a);a=mod(a*a);b=Math.floor(b/2);}return v;}
  let w;
  for(let a=2;w===undefined;a++){
    const v=pow(a,(p-1)/t);let cur=1,order=0;do{cur=mod(cur*v);order++;}while(cur!==1);
    if(order===t)w=v;
  }
  const x=new Int32Array(t),y=new Int32Array(t);x[0]=y[0]=1;
  for(let j=1;j<t;j++)x[j]=mod(x[j-1]*w);
  for(let j=1;j<t;j++)y[j]=x[t-j];
  const chord=[],isOld=new Uint8Array(p);
  for(let j=1;j<=Math.floor(t/2);j++){const a=mod(2-x[j]-y[j]);if(!a||isOld[a])throw Error('old chord collision');isOld[a]=1;chord.push(a);}
  const points=new Uint8Array(p);for(const a of x)points[a]=1;
  const inverses=new Int32Array(p);inverses[1]=1;
  for(let a=2;a<p;a++)inverses[a]=p-mod(Math.floor(p/a)*inverses[p%a]);
  let tested=0,retained=0,largest=0;
  for(const lambda of chord)for(let P=0;P<p;P++){
    if(P===1)continue;
    const Q=mod(1+lambda*inverses[P===0?p-1:P-1]);
    if((P===0&&Q===0)||(points[P]&&mod(P*Q)===1))continue;
    tested++;
    const constant=mod(1+P*Q);
    let n=0;
    for(let j=0;j<t;j++)n+=isOld[mod(constant-P*y[j]-Q*x[j])];
    largest=Math.max(largest,n);
  }
  return {t,p,w,tested,retained,largest,threshold:Math.floor(t/2),passed:largest<Math.floor(t/2)};
}

const rows=JSON.parse(readFileSync(new URL('receipts/lean-small-parameters.json',import.meta.url),'utf8'));
let tested=0;
assert.deepEqual(rows.map(v=>v.t),Array.from({length:48},(_,i)=>4+i));
for(const {t,p,w,bound,observed,tested:expected} of rows){
  const result=exactOnePin(t,p);
  assert.equal(result.w,w);
  assert.equal(result.largest,observed);
  assert.equal(result.tested,expected);
  assert.ok(observed<=bound);
  tested+=result.tested;
  for(let h=4;h<=t;h++)for(let n=Math.max(5,t,h+1);2*n<3*h;n++){
    const s=Math.floor(n/2)-Math.floor(t/2);
    assert.ok(bound+2*s<h || (n===8 && h===6 && t===6 && bound<=4));
  }
}
console.log('Verified all '+rows.length+' polygon orders and '+tested+' pinned candidates.');
