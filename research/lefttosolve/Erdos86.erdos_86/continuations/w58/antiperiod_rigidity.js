'use strict';

// node antiperiod_rigidity.js
const check=(ok,message)=>{if(!ok)throw Error(message);};
function parity(x){let p=0;while(x){p^=1;x&=x-1;}return p;}
function makeRows(n,fn){
  return Array.from({length:n},(_,i)=>Uint8Array.from({length:2**n},(_,x)=>fn(i,x)));
}
function antiperiods(row){
  const a=[];
  for(let shift=1;shift<row.length;shift++){
    let x=0;while(x<row.length&&row[x]!==row[x^shift])x++;
    if(x===row.length)a.push(shift);
  }
  return a;
}
function measure(rows){
  const n=rows.length,N=rows[0].length,counts=Array(5).fill(0),weights=[];
  for(let i=0;i<n;i++){
    weights.push(rows[i].reduce((s,b)=>s+b,0)/2);
    for(let x=0;x<N;x++) {
      check(rows[i][x]===rows[i][x^(1<<i)],'undirected edge');
      if(x&(1<<i))continue;
      for(let j=0;j<i;j++)if(!(x&(1<<j))){
        counts[rows[i][x]+rows[i][x^(1<<j)]+rows[j][x]+rows[j][x^(1<<i)]]++;
      }
    }
  }
  return {counts,weights};
}
function cubic() {
  const m=8,X=4,N=12,xmask=15,ymask=240,odd=10;
  const rows=makeRows(N,(i,x)=>{
    if(i>=m)return parity(x&~(1<<i));
    const a=parity(x&3),b=parity(x&12),q=(a&b)^parity(x&odd);
    const rowGradient=parity(x&xmask&~(3<<(2*Math.floor(i/2))));
    if(!(x&256))return i<X?rowGradient^(i&1):q^parity(x&ymask&~(1<<i));
    const R=i<X?rowGradient:0;
    const T=i<X?((i&1)*parity(x&ymask)):parity(x&(odd|(ymask&~(1<<i))));
    return parity(x&((1<<i)-1))^((x>>11)&1)^(((x>>9)&1)&R)^(((x>>10)&1)&T);
  });
  const result=measure(rows), anti=rows.slice(0,m).map(r=>antiperiods(r).length);
  check(anti.every(k=>k===0)&&result.weights.every(k=>k===1024),'cubic antiperiod rigidity');
  check(result.counts[0]===2048&&result.counts[4]===0,'cubic exact vacancy');
  const degrees=rows.map(row=>{
    const coefficients=row.slice();let deg=0;
    for(let i=0;i<N;i++)for(let x=0;x<coefficients.length;x++)if(x&(1<<i))coefficients[x]^=coefficients[x^(1<<i)];
    for(let x=0;x<coefficients.length;x++)if(coefficients[x])deg=Math.max(deg,x.toString(2).replaceAll('0','').length);
    return deg;
  });
  check(Math.max(...degrees)===3,'actual Boolean degree');
  let changedMultiplicityChecks=0,coveredChildFaces=0;
  const shift=ymask,children=[0,1].map(c=>makeRows(N,(i,x)=>{
    if(!(x&256)&&i>=X&&i<m)return parity(x&((1<<m)-1)&~(1<<i))^c;
    return rows[i][x^(c?shift:0)];
  }));
  for(let i=0;i<N;i++)for(let x=0;x<2**N;x++)if(!(x&(1<<i))) {
    check(children[0][i][x]+children[1][i][x]===rows[i][x]+rows[i][x^shift],'selector trade multiplicity');
    changedMultiplicityChecks++;
  }
  for(const child of children) {
    const measured=measure(child);check(measured.counts[0]===0&&measured.counts[4]===0,'covered child');
    check(measured.weights.every((v,i)=>v===result.weights[i]),'selector trade directional counts');
    coveredChildFaces+=measured.counts.reduce((a,b)=>a+b,0);
  }
  return {mainAntiperiodCounts:anti,degrees,...result,changedMultiplicityChecks,coveredChildFaces};
}
function exhaustiveLift(){
  let examined=0,faces=0,mainShifts=0;
  const m=3,L=2,s=2,n=m+L+1+s, selectorMask=3<<(m+L+1);
  for(let mask=0;mask<4096;mask++){
    const base=makeRows(m,(i,x)=> {
      const slot=(x&((1<<i)-1))+((x>>(i+1))<<i);
      return (mask>>(4*i+slot))&1;
    });
    const old=measure(base);if(old.counts[4])continue;
    const chi=base.map((row,i)=>{
      const anti=antiperiods(row);
      for(let v=1;v<8;v++)if(!(v&(1<<i))&&anti.every(a=>parity(a&v)))return v;
      throw Error('missing separating character');
    });
    const c=Array.from({length:m},()=>new Uint8Array(m));
    for(let i=0;i<m;i++)for(let j=0;j<i;j++){
      const sol=[0,1,2,3].find(a=>parity(a&(i+1))===((chi[i]>>j)&1)&&
        parity(a&(j+1))===((chi[j]>>i)&1));
      check(sol!==undefined,'symmetric row system');c[i][j]=c[j][i]=sol;
    }
    const rows=makeRows(n,(i,x)=>{
      if(i>=m)return parity(x&~(1<<i));
      if(x&selectorMask)return base[i][x&7];
      let u=0;for(let j=0;j<m;j++)if(x&(1<<j))u^=c[i][j];
      return parity(x&((1<<i)-1))^((x>>(m+L))&1)^parity((x>>m)&3&u);
    });
    const actual=measure(rows);
    for(let i=0;i<m;i++){
      check(!antiperiods(rows[i]).length,'no main antiperiod');
      check(actual.weights[i]===old.weights[i]*24+16,'row density');
    }
    check(actual.weights.slice(m).every(k=>k===64),'gate row density');
    check(actual.counts[4]===0&&actual.counts[0]===24*old.counts[0],'exact lifted vacancies');
    examined++;faces+=actual.counts.reduce((a,b)=>a+b,0);mainShifts+=m*(2**n-1);
  }
  return {sources:examined,geometricFaces:faces,nonzeroMainRowShiftTests:mainShifts};
}

function cubicConditional(t) {
  const word=1<<t,mask=word-1,counts=Array(word).fill(0);
  for(let x=0;x<word;x++)for(let y=0;y<word;y++)for(let u=0;u<word;u++) {
    counts[x]+=1-2*parity(x&y);
    counts[x]+=1-2*(1^parity(y&u));
  }
  check(counts.reduce((a,b)=>a+b,0)===0,'cubic marked row is balanced');
  for(let x=0;x<word;x++)check(counts[x]===(x===0?word*word:0)-word,'conditional sign');
  for(let v=1;v<word;v++) {
    const coefficient=counts.reduce((s,b,x)=>s+(1-2*parity(x&v))*b,0);
    check(coefficient===word*word,'nonzero marginal spectrum');
  }
  return {blockLength:t,inputAssignments:2*word**3,requiredDivisor:word,
    conditionalSignAtZero:counts[0],conditionalSignAway:counts[mask]};
}


function spectrum(t,sharp) {
  const N=2**t;
  const sign=Array.from({length:N},(_,x)=>{
    let b=0;for(let i=0;i<t;i+=2)b^=((x>>i)&(x>>(i+1))&1);
    return 1-2*b;
  });
  let removed=0;
  if(sharp){
    const sites=new Set([0,...Array.from({length:t},(_,i)=>1<<i)]),m=2**(t/2-1);
    for(let x=0;sites.size<m&&x<N;x++)if(sign[x]===1)sites.add(x);
    for(const x of sites){check(sign[x]===1,'positive switched site');sign[x]=-1;}
    removed=sites.size;check(removed===m,'balanced correction size');
  }
  const walsh=sign.slice();
  for(let step=1;step<N;step*=2)for(let i=0;i<N;i+=2*step)for(let j=0;j<step;j++){
    const a=walsh[i+j],b=walsh[i+j+step];walsh[i+j]=a+b;walsh[i+j+step]=a-b;
  }
  check(walsh[0]===(sharp?0:2**(t/2))&&walsh.slice(1).every(c=>c!==0),'all nonconstant modes');
  if(!sharp)check(walsh.every(c=>Math.abs(c)===2**(t/2)),'bent product factors');
  return {transverseBlock:t,removed,nonzeroNonconstant:walsh.slice(1).filter(c=>c!==0).length,
    requiredDivisor:N};
}

console.log(JSON.stringify({cubic:cubic(),general:exhaustiveLift(),exactAveraging:[1,2,3,4,5,6].map(cubicConditional),twoBlocks:[2,4,6,8,10,12].map(t=>spectrum(t,false)),fullTransverse:[10,12,14,16].map(t=>spectrum(t,true))},null,2));
