import assert from 'node:assert/strict';

// Each vertex is the overlapping 2r-bit input window. Read one new
// eastern bit per transition. The triangular rule output is the bit at
// time r. Keep white-output edges, then test all black exits. A repeated
// reachable set proves that all later distance choices repeat.
function survey(r) {
  const d=r-1, n=((d%2===0?5:1)*2**d-2)/3;
  let left=0;
  for(let i=0;i<r;i++){const x=1-r+i;const b=x===0?1:(Math.floor(n/2**(-x-1))%2); left+=b*2**i;}
  let states=new Set(Array.from({length:2**r},(_,z)=>left+z*2**r));
  const seen=new Map(), layer=[]; const size=2**(2*r), k=size>>1;
  const vals=new Uint8Array(size*2);
  for(let i=0;i<vals.length;i++){let w=i;for(let j=0;j<r;j++)w=w^((w>>>1)|(w>>>2));vals[i]=w&1;}
  for(let x=1;x<=180;x++){
    const key=[...states].sort((a,b)=>a-b).join(',');
    if(seen.has(key))return {r,n,cycle:[seen.get(key),x],layer};
    seen.set(key,x);
    let black=0,next=new Set();
    for(const s of states){for(let b=0;b<2;b++){const w=s+b*size;if(vals[w])black++;else next.add((s>>>1)+b*k);}}
    layer.push([x,states.size,black,next.size]);states=next;
    if(!states.size)return {r,n,layer};
  }
  return {r,n,layer,unresolved:true};
}

function direct(r, horizon) {
  const size=2**(r+horizon), counts=Array(horizon+1).fill(0), representatives={};
  const d=r-1, n=((d%2===0?5:1)*2**d-2)/3;
  for(let e=0;e<size;e++){
    let v=e;
    for(let k=0;k<r;k++)v=(2*v+1)^(v|(v>>>1));
    let j=0; while(j<horizon&&((v>>>j)&1)===0)j++;
    counts[j]++;
    if(j<horizon && representatives[j+1]===undefined) representatives[j+1]=e;
  }
  for(const [distance,e] of Object.entries(representatives)){
    const reach=Number(distance)+r+1;
    let row=Array.from({length:reach*2+1},(_,i)=>{
      const x=i-reach;
      return x<0?(Math.floor(n/2**(-x-1))%2):x===0?1:(Math.floor(e/2**(x-1))%2);
    });
    for(let t=0;t<=r;t++){
      assert.equal(row[reach],t<r?1:0);
      if(t===r)break;
      row=row.map((b,i)=>(row[i-1]||0)^(b|(row[i+1]||0)));
    }
    for(let x=1;x<=Number(distance);x++)assert.equal(row[reach+x],Number(x===Number(distance)));
  }
  return {r,n,horizon,assignments:size,counts,representatives};
}

const automata=Array.from({length:9},(_,i)=>survey(i+1));
const directRows=[[4,4],[5,4],[6,11],[7,11],[8,2],[9,2]].map(([r,h])=>direct(r,h));
for(const q of directRows) {
  const s=automata[q.r-1], valid=s.layer.filter(v=>v[2]>0).map(v=>v[0]);
  for(let d=1;d<=q.horizon;d++)assert.equal(q.counts[d-1]>0,valid.includes(d));
  if(q.r>=6)assert.equal(q.counts[q.horizon],0);
}
for(const s of automata.slice(0,5)){
  assert.equal(s.unresolved,undefined);
  assert.notEqual(s.cycle,undefined);
  for(const l of s.layer)assert.equal(l[2]>0,s.r<4||l[0]!==4);
}

// Build all eastern truth tables simultaneously. A lane at index x
// is the physical result for the binary seed x.
function parallel(r,h) {
  const w=r+h,count=2**w,mask=(1n<<BigInt(count))-1n;
  let planes=[];
  for(let j=0;j<w;j++){
    const block=1n<<BigInt(2**j);
    planes.push((mask/(block+1n))*block);
  }
  for(let t=0;t<r;t++){
    const next=[];
    for(let j=0;j+1<planes.length;j++)
      next.push((j?planes[j-1]:mask)^(planes[j]|planes[j+1]));
    planes=next;
  }
  let pale=mask;
  const counts=[];
  const ones=new Map([['0',0],['1',1],['2',1],['3',2],['4',1],['5',2],['6',2],['7',3],
    ['8',1],['9',2],['a',2],['b',3],['c',2],['d',3],['e',3],['f',4]]);
  const pop=n=>Array.from(n.toString(16),x=>ones.get(x)).reduce((a,b)=>a+b,0);
  for(const row of planes){counts.push(pop(pale&row)); pale&=mask^row;}
  counts.push(pop(pale));
  return counts;
}
for(const a of directRows)assert.equal(JSON.stringify(parallel(a.r,a.horizon)),JSON.stringify(a.counts));

console.log(JSON.stringify({automata,directRows},null,2));
