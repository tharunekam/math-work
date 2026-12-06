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
  adaptiveBanks:0, coupledInputPairs:0, finiteFloors:0, retainedWedges:0, maskedCouplings:0,
  quantumProgressChecks:0, quantumOverlapChecks:0, componentPredictions:0};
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
  const parity = v => {v^=v>>2;v^=v>>1;return v&1;};
  const hadamard = a => a.map((_,y)=>a.reduce((s,v,i)=>s+(parity(i&y)?-v:v),0)/2);
  for(let j=0;j<n;++j){
    const states=[], error=[];
    for(let x=0;x<N;++x){
      // All states have norm 8, so inner products, query mass and error
      // probabilities below have the same integer scaling by 64.
      const start=Array.from({length:4},(_,i)=>parity((j+1)&i)?-4:4);
      const oracle=a=>a.map((v,i)=>i<n && ((x>>i)&1)?-v:v);
      const mid=hadamard(oracle(start)),end=hadamard(oracle(mid));
      states[x]=[start,mid,end];
      verify(end.every(Number.isInteger)&&end.reduce((a,z)=>a+z*z,0)===64,"normalized circuit");
      error[x]=end.reduce((v,z,i)=>v+(parity(i&(j%3+1))!==bit[x][j]?z*z:0),0);
    }
    for(const c of [0,1]){
      const score=[0,0,0],charge=[0,0];let transitions=0,weightedErr=0;
      for(let x=0;x<N;++x)for(let i=0;i<n;++i)if(bit[x][i]===c){
        const y=x^(1<<i);
        for(let t=0;t<2;++t)charge[t]+=states[x][t][i]**2;
        if(bit[x][j]===bit[y][j])continue;
        transitions++;weightedErr+=error[x];
        for(let t=0;t<3;++t)for(let a=0;a<4;++a)score[t]+=states[x][t][a]*states[y][t][a];
      }
      for(let t=0;t<2;++t){
        verify(Math.abs(score[t]-score[t+1])<=2*charge[t],"masked query progress");
        totals.quantumProgressChecks++;
      }
      verify(score[2]**2<=4*64*transitions*weightedErr,"masked final overlap");
      totals.quantumOverlapChecks++;
    }
  }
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
    let occupiedChanges=0;
    for(let i=0;i<n;++i)for(let j=0;j<n;++j)
      occupiedChanges+=w[i]*w[j]*(flip[i][j]-missingFlip[i][j]);
    verify(2*occupiedChanges>=power,"retained wedge count");
    totals.retainedWedges++;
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
        for(const c of [0,1]){
          let visitsC=0, errorsC=0, switchesC=0;
          for(let x=0;x<N;++x)if(bit[x][i]===c){
            visitsC+=(queries[x]>>i)&1;
            errorsC+=+(prediction[x]!==bit[x][j]);
            switchesC+=+(bit[x][j]!==bit[x^(1<<i)][j]);
          }
          verify(switchesC<=visitsC+2*errorsC,"masked adaptive cost");
          totals.maskedCouplings++;
        }
        cost+=visits;variation+=missingFlip[i][j];
      }
    }
    verify(variation<=cost+2*m*err,"bank cost");
    const left=BigInt(2*cost+4*m*err+N*m);
    verify(left*32768n*BigInt(N)**8n*BigInt(m)**7n>=BigInt(mass)**9n,"adaptive query bound");
    for(const color of [0,1]){
      const group=new Int8Array(N).fill(-1);let k=0;
      for(let start=0;start<N;++start)if(group[start]<0){
        group[start]=k;const queue=[start];
        for(let a=0;a<queue.length;++a){const x=queue[a];for(const i of J)if(bit[x][i]===color){
          const y=x^(1<<i);if(group[y]<0){group[y]=k;queue.push(y);}
        }}
        k++;
      }
      let errC=0,tC=0;
      for(const j of J){
        const hist=Array.from({length:k},()=>[0,0]);
        for(let x=0;x<N;++x)hist[group[x]][bit[x][j]]++;
        errC+=hist.reduce((a,h)=>a+Math.min(...h),0);
        for(const i of J)tC+=color?flip[i][j]-missingFlip[i][j]:missingFlip[i][j];
      }
      verify(tC<=2*m*errC,"component predictor");
      totals.componentPredictions++;
    }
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
