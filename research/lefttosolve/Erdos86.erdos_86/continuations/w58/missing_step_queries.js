"use strict";

function verify(value, message) {
  if (!value) throw Error(message);
}

function incidence(n) {
  const N = 1 << n;
  const ids = Array.from({length:N}, () => new Array(n));
  let count = 0;
  for (let i = 0; i < n; ++i) {
    for (let x = 0; x < N; ++x) {
      if (x & (1 << i)) continue;
      ids[x][i] = ids[x ^ (1 << i)][i] = count++;
    }
  }
  return ids;
}

const totals = {q3:0, q4:0, q4Masks:4096, weightedLaws:0, pairTests:0,
  adaptiveBanks:0, coupledInputPairs:0, finiteFloors:0};
const ids3 = incidence(3), ids4 = incidence(4);
function audit(mask, ids) {
  const N = ids.length, n = ids[0].length;
  const bit = ids.map(row => row.map(id => (mask >>> id) & 1));
  const sums = Array.from({length:n}, (_,i) => bit.reduce((s,row) => s+row[i],0));
  const matrix = () => Array.from({length:n}, () => Array(n).fill(0));
  const bad=matrix(), adjacent=matrix(), mixed=matrix(), flip=matrix(), missingFlip=matrix();
  for (let x=0;x<N;++x) for (let i=0;i<n;++i) for (let j=0;j<n;++j) {
    if (i===j) continue;
    const a=bit[x][i], b=bit[x][j], c=bit[x^(1<<i)][j], d=bit[x^(1<<j)][i];
    const ones=a+b+c+d;
    if (ones===4) return;
    const corner=+(ones===2 && a!==d && b!==c);
    bad[i][j] += +(ones===1 || corner);
    adjacent[i][j]+=corner;
    mixed[i][j]+=a*(1-b)*c*d;
    flip[i][j]+=+(b!==c);
    missingFlip[i][j]+=(1-a)*+(b!==c);
  }
  totals[n===3?"q3":"q4"]++;
  for(let i=0;i<n;++i)for(let j=0;j<n;++j) {
    verify(bad[i][j]===missingFlip[i][j]+missingFlip[j][i],"four-side change");
    totals.pairTests++;
  }
  for(let code=1;code<3**n;++code){
    let next=code;
    const w=Array.from({length:n},()=>{const a=next%3;next=Math.floor(next/3);return a;});
    const W=w.reduce((a,b)=>a+b,0), S=w.reduce((a,b)=>a+b*b,0);
    const pNum=w.reduce((a,b,i)=>a+b*sums[i],0);
    let T=0, D=0, A=0, power=0;
    for (let i=0;i<n;++i) for (let j=0;j<n;++j) {
      T+=w[i]*w[j]*mixed[i][j]; D+=w[i]*w[j]*bad[i][j]; A+=w[i]*w[j]*adjacent[i][j];
    }
    for(const row of bit) {
      const r=w.reduce((a,b,i)=>a+b*row[i],0);
      power += r*r-w.reduce((a,b,i)=>a+b*b*row[i],0);
    }
    verify(8*T===4*power-A,"weighted far-pair identity");
    verify(32768n*BigInt(D+N*S)*BigInt(N)**8n*BigInt(W)**7n>=BigInt(pNum)**9n,"weighted floor");
    totals.weightedLaws++;totals.finiteFloors++;
  }
  for(let bank=1;bank<N;++bank) {
    const J=Array.from({length:n},(_,i)=>i).filter(i=>(bank>>i)&1);
    const m=J.length;
    let cost=0, err=0, mass=0, variation=0;
    for (const j of J){
      const available=J.filter(i=>i!==j);
      const transcript=[], queries=[], histogram=new Map();
      for(let x=0;x<N;++x){
        const exterior=x&~bank;
        let query=0, information=0;
        if (available.length && (exterior+j)%3!==1) {
          const t=(exterior+j)%available.length, a=available[t];
          query|=1<<a;
          if (((x>>a)&1) && available.length>1 && (exterior+j)%3===2)
            query|=1<<available[(t+1)%available.length];
          information=x&query;
        }
        const key=exterior+"_"+query+"_"+information;
        queries[x]=query;transcript[x]=key;
        const pair=histogram.get(key)||[0,0];pair[bit[x][j]]++;
        histogram.set(key,pair);
      }
      const prediction=transcript.map(key=>+(histogram.get(key)[1]>histogram.get(key)[0]));
      let rowErr=0;
      for(let x=0;x<N;++x) rowErr+=+(prediction[x]!==bit[x][j]);
      err+=rowErr;mass+=sums[j];
      for(const i of J){
        let visits=0;
        for(let x=0;x<N;++x){
          if((queries[x]>>i)&1)visits++;
          else verify(transcript[x]===transcript[x^(1<<i)],"coupled adaptive transcript");
          totals.coupledInputPairs++;
        }
        verify(flip[i][j]<=visits+2*rowErr,"individual query coupling");
        cost+=visits;variation+=missingFlip[i][j];
      }
    }
    verify(variation<=cost+2*m*err,"bank cost");
    const left=BigInt(2*cost+4*m*err+N*m);
    verify(left*32768n*BigInt(N)**8n*BigInt(m)**7n>=BigInt(mass)**9n,"adaptive query bound");
    totals.adaptiveBanks++;
  }
}

for(let mask=0;mask<4096;++mask) audit(mask,ids3);
let state=20261206;
for(let j=0;j<totals.q4Masks;++j) {
  state=(Math.imul(state,1664525)+1013904223)>>>0;
  audit(state,ids4);
}
console.log(JSON.stringify(totals,null,2));
