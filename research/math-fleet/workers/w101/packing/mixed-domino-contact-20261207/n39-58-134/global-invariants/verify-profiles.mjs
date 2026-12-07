import fs from 'node:fs';
import assert from 'node:assert/strict';

const input = JSON.parse(fs.readFileSync(new URL('./profile-certificates.json', import.meta.url)));
const anchorMasks = ['4402e7f8','450243bf','44047f66','5fb178','1401fdb2','18053f66'];
function verify(data) {
  assert.equal(data.prefix,39);
  assert.equal(data.side,134);
  assert.deepEqual(data.profiles.map(x=>x.id),anchorMasks);
  for(const z of data.profiles) {
    const mask = BigInt('0x'+z.id);
    const K = Array.from({length:39},(_,i)=>i+1).filter(k=>!(mask & (1n<<BigInt(k-1))));
    assert.deepEqual(z.labels,K);
    assert.equal(K.length,25);
    assert.equal(K.reduce((sum,k)=>sum+k*(k+1),0),data.side**2);
    const tally = Array(2*K.length).fill(0);
    assert.equal(z.integerCombined.length,2*data.side);
    for(const row of z.integerCombined) {
      assert(row.every(d=>Number.isInteger(d)&&d>=0&&d<tally.length));
      assert.equal(new Set(row.map(d=>d>>1)).size,row.length);
      assert.equal(row.reduce((sum,d)=>sum+K[d>>1]+d%2,0),data.side);
      for(const d of row)++tally[d];
    }
    assert.deepEqual(tally,K.flatMap(k=>[k+1,k]));
    const W=K.map((k,i)=>k+((z.rotationMask>>i)&1));
    const H=K.map((k,i)=>2*k+1-W[i]);
    assert.deepEqual(z.widths,W);assert.deepEqual(z.heights,H);
    assert.equal(H.filter(h=>h%4===2).length%2,0);
    assert.equal(W.filter(w=>w%4===2).length%2,0);
    for(const [name,width,height] of [['horizontal',W,H],['vertical',H,W]]) {
      const p=z[name],den=BigInt(p.denominator),counts=K.map(()=>0n);
      let total=0n;
      assert(den>0n);
      for(const line of p.rows) {
        const n=BigInt(line.weight);
        assert(n>0n);
        assert.equal(line.labels.length,new Set(line.labels).size);
        const indices=line.labels.map(k=>K.indexOf(k));
        assert(indices.every(i=>i>=0));
        assert.equal(indices.reduce((s,i)=>s+width[i],0),data.side);
        for(const i of indices)counts[i]+=n;
        total+=n;
      }
      assert.equal(total,BigInt(data.side)*den);
      assert.deepEqual(counts,height.map(h=>BigInt(h)*den));
    }
  }
}
function components(n,steps) {
  const seen=Array(n).fill(false),parts=[];
  for(let i=0;i<n;i++)if(!seen[i]) {
    const group=[i];seen[i]=true;
    for(let j=0;j<group.length;j++)for(const step of steps)for(const sign of [-1,1]){
      const k=group[j]+sign*step;
      if(k>=0&&k<n&&!seen[k]){seen[k]=true;group.push(k);}
    }
    parts.push(group.sort((a,b)=>a-b));
  }
  return parts;
}
const xs=Array.from({length:134},(_,i)=>i);
assert.deepEqual(components(134,[33,35]),[xs]);
assert.deepEqual(components(134,[34,36]),[xs.filter(x=>!(x%2)),xs.filter(x=>x%2)]);
assert.deepEqual(components(134,[35,37]),[xs]);
verify(input);
console.log('6 anchors; 1608 integer combined lines; 12 fixed-axis rational profiles; 3 finite strip graphs verified');
