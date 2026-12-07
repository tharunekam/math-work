import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

function residue(a,m) {
  return (a%m+m)%m;
}
function power(a,n,m) {
  let result=1n;
  a=residue(a,m);
  while(n>0n) {
    if(n%2n) result=result*a%m;
    a=a*a%m;
    n/=2n;
  }
  return result;
}
function squareRoot(n) {
  assert.ok(n>=0n);
  if(n<2n) return n;
  let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;) {
    const b=(a+n/a)/2n;
    if(b>=a) return a;
    a=b;
  }
}
function coordinates(n,d,roots) {
  const factors=roots.map(e=>n-e*d*d);
  const zero=factors.indexOf(0n);
  if(zero>=0) factors[zero]=factors.filter(x=>x!==0n).reduce((a,b)=>a*b,1n);
  return factors;
}
function localClass(a,p) {
  assert.notEqual(a,0n);
  let exponent=0;
  while(a%p===0n) {
    exponent^=1;
    a/=p;
  }
  if(p===2n) {
    const unit=Number(residue(a,8n));
    return exponent+2*Number(unit===3||unit===7)+4*Number(unit===3||unit===5);
  }
  return exponent+2*Number(power(a,(p-1n)/2n,p)!==1n);
}
function span(values,zero) {
  const group=new Set([zero]);
  for(const value of values) for(const x of [...group]) group.add(x^value);
  return group;
}
function parity(mask) {
  let result=0;
  while(mask) {
    result^=1;
    mask&=mask-1;
  }
  return result;
}
function rank(matrix,width) {
  const rows=matrix.map(row=>row.slice());
  let used=0;
  for(let column=0;column<width;column++) {
    const j=rows.findIndex((row,index)=>index>=used && row[column]);
    if(j<0) continue;
    [rows[used],rows[j]]=[rows[j],rows[used]];
    for(let i=0;i<rows.length;i++) if(i!==used && rows[i][column]) {
      for(let k=column;k<width;k++) rows[i][k]^=rows[used][k];
    }
    used++;
  }
  return used;
}
function verify(row) {
  const [a,b,c]=row.abc.map(BigInt),p=BigInt(row.p),q=BigInt(row.q);
  assert.ok(0n<a && a<b && b<c);
  assert.equal(p,c*(b-a));
  assert.equal(q,b*(c-a));
  const roots=[0n,p,q],labels=[-1n,...row.primes.map(BigInt)],width=labels.length;
  assert.equal(width,17);
  assert.equal(new Set(row.primes).size,row.primes.length);
  for(const ell of labels.slice(1)) {
    assert.ok(ell>=2n);
    for(let d=2n;d*d<=ell;d++) assert.notEqual(ell%d,0n);
  }
  for(let gap of [2n*p,q,q-p]) {
    for(const ell of labels.slice(1)) while(gap%ell===0n) gap/=ell;
    assert.equal(gap,1n);
  }
  const conditions=[Array.from({length:2*width},(_,i)=>Number(i===0))];
  assert.deepEqual(row.selmer.local.map(local=>local.p),row.primes.map(String));
  for(const local of row.selmer.local) {
    const ell=BigInt(local.p),bits=ell===2n?3:2;
    const images=local.witnesses.map(([n,d,expected])=>{
      const cs=coordinates(BigInt(n),BigInt(d),roots).map(v=>localClass(v,ell));
      assert.equal(cs[0]^cs[1]^cs[2],0);
      const value=cs[0]+(cs[1]<<bits);
      assert.equal(value,expected);
      return value;
    });
    const subgroup=span(images,0);
    assert.equal(subgroup.size,ell===2n?8:4);
    assert.deepEqual([...subgroup].sort((a,b)=>a-b),local.image);
    const loc=labels.map(x=>localClass(x,ell)),columns=[...loc,...loc.map(x=>x<<bits)];
    for(let mask=1;mask<1<<(2*bits);mask++) {
      if([...subgroup].some(value=>parity(value&mask))) continue;
      conditions.push(columns.map(value=>parity(value&mask)));
    }
  }
  const constraintRank=rank(conditions,2*width);
  assert.equal(constraintRank,24);
  assert.equal(2*width-constraintRank-2,8);
  function global(value) {
    const bits=[Number(value<0n)];
    if(value<0n) value=-value;
    for(const ell of labels.slice(1)) {
      let odd=0;
      while(value%ell===0n) {
        value/=ell;
        odd^=1;
      }
      bits.push(odd);
    }
    assert.equal(squareRoot(value)**2n,value);
    return bits;
  }
  assert.deepEqual(row.sourceMarks.map(m=>m.x),['0','1','4']);
  for(const mark of row.sourceMarks) {
    const x=BigInt(mark.x),y=BigInt(mark.y);
    assert.equal((1n+a*x)*(1n+b*x)*(1n+c*x),y*y);
    assert.deepEqual(mark.point,[String(b*c*(1n+a*x)),String(a*b*c*y)]);
  }
  assert.deepEqual(row.gens,[...row.sourceMarks.map(m=>m.point),...row.extra]);
  for(const pair of row.gens) {
    const [x,y]=pair.map(BigInt);
    assert.equal(y*y,x*(x-p)*(x-q));
  }
  const images=[0n,p,...row.gens.map(P=>BigInt(P[0]))].map(x=>{
    const cs=coordinates(x,1n,roots);
    return [...global(cs[0]),...global(cs[1])];
  });
  const globalRank=rank(images,2*width);
  assert.equal(globalRank,10);
  const encoded=images.map(bits=>bits.reduce((m,bit,i)=>m|(BigInt(bit)<<BigInt(i)),0n));
  assert.deepEqual(encoded.map(String),row.kummer);
  assert.equal(span(encoded,0n).size,1024);
  return {abc:row.abc,localConstraintRank:constraintRank,kummerDimension:globalRank,
    rankLower:globalRank-2,rankUpper:2*width-constraintRank-2,
    knownPositiveInputs:row.sourceMarks.slice(1).map(m=>[m.x,m.y])};
}

const packet=JSON.parse(readFileSync(new URL('certificates.json',import.meta.url),'utf8'));
for(const row of packet.rows) console.log(JSON.stringify(verify(row)));
