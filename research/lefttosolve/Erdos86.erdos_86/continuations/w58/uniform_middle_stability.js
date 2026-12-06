"use strict";

function check(test, message) { if (!test) throw new Error(message); }
function pop(z) {
  z-=(z>>>1)&0x55555555;
  z=(z&0x33333333)+((z>>>2)&0x33333333);
  return (((z+(z>>>4))&0x0f0f0f0f)*0x01010101)>>>24;
}
function parity(z) { return pop(z)&1; }
function clipping(z,k) { return Math.max(-k,Math.min(k,z)); }

function blocks() {
  let arrays=0, gaugeValues=0;
  for(let d=1;d<=8;d++) {
    for(let code=0;code<3**d;code++) {
      let raw=code, variance=0;
      const values=[];
      for(let i=0;i<d;i++){
        const w=1+raw%3;raw=Math.floor(raw/3);variance+=w*w;values.push(w);
      }
      let positive=0, second=0, fourth=0;
      for(let x=0;x<1<<d;x++) {
        const z=values.reduce((s,w,j)=>s+((x>>j)&1?-w:w),0);
        positive+=+(z>0&&4*z*z>=variance);
        second+=z*z;fourth+=z**4;gaugeValues++;
      }
      check(second===(1<<d)*variance&&fourth<=3*(1<<d)*variance**2,"independent block moments");
      check(32*positive>=3*(1<<d),"block upper-event lower bound");
      arrays++;
    }
  }
  return {arrays,gaugeValues};
}

function localDifferences() {
  let directions=0,thresholds=0;
  for(let q=2;q<=16;q+=2)for(let t=-35;t<=35;t+=2)for(let u=-35;u<=35;u+=2){
    const slope=z=>(clipping(z+1,q)-clipping(z-1,q))/2;
    check(slope(t)===+(Math.abs(t)<q)&&slope(u)===+(Math.abs(u)<q),"discrete clipped derivative");
    for(const sign of [-1,1]) {
      const D=sign*(slope(t)-slope(u));
      check(Number.isInteger(D)&&Math.abs(D)<=1,"one-unit face defect");
      directions++;
    }
    thresholds++;
  }
  return {directions,thresholds};
}

function positiveSeed(d) {
  const nx=4*Math.floor((d-1)/8), old=d-1, all=(1<<old)-1;
  const Y=all^((1<<nx)-1), pairs=nx/2;
  const M=Array.from({length:pairs},(_,j)=>1<<(2*j)).reduce((s,b)=>s|b,0);
  const maps=Array.from({length:8},(_,t)=>((t&1)?Y:0)^((t&2)?M:0)^((t&4)?1:0));
  check(nx>=4&&new Set(maps).size===8&&pairs%2===0,"eight centring translations");
  function star(x) {
    let sum=0,linear=0;
    for(let j=0;j<pairs;j++){sum+=parity((x>>(2*j))&3);linear^=(x>>(2*j+1))&1;}
    const Q=((sum*(sum-1)/2)&1)^linear,yp=parity(x&Y);
    let bits=parity(x&all)?1<<old:0;
    for(let i=0;i<nx;i++) if((sum&1)^parity((x>>(2*(i>>1)))&3)^(i&1))bits|=1<<i;
    for(let j=nx;j<old;j++) if(Q^yp^((x>>j)&1))bits|=1<<j;
    return bits;
  }
  return {nx,ny:old-nx,maps,star};
}

function stack(d,K) {
  const s=Math.log2(K),N=d+s,V=1<<N,main=(1<<d)-1,all=V-1,q=K/2;
  const {nx,ny,star,maps}=positiveSeed(d);
  const counts=new Uint8Array((1<<d)*d),coveredBank=new Uint32Array((1<<d)*q);
  function intended(x,i){
    const lo=(1<<i)-1,hi=main^(lo|(1<<i));
    const S=(d-1-i-2*pop(x&hi))-(i-2*pop(x&lo));
    const sign=parity(x&(main^(1<<i)))?-1:1;
    return sign*clipping(S,q);
  }
  for(let x=0;x<=main;x++)for(let i=0;i<d;i++){
    const z=intended(x,i),r=(q+z)/2;
    check(Number.isInteger(r)&&r>=0&&r<=q,"integral slot reserve");
    counts[x*d+i]=(K+z)/2;
    const plus=!parity(x&(main^(1<<i)));
    for(let b=0;b<q;b++) if(plus?b<r:b>=q-r)coveredBank[x*q+b]|=1<<i;
    check(intended(main^x,i)===-z,"all-ones complement");
  }
  const H=new Uint32Array(V), physical=new Uint8Array(V*N);
  for(let x=0;x<V;x++){
    const selector=x>>d,old=x&main,layer=old^(parity(selector)?main:0);
    const m=selector<q?star(layer^maps[selector%8]):coveredBank[layer*q+selector-q];
    const selectorBits=(parity(x)?x:(all^x))&(all^main);
    H[x]=m|selectorBits;
  }
  let edges=0;
  const rows=Array(N).fill(0);
  for(let x=0;x<V;x++){
    const base=(x&main)^(parity(x>>d)?main:0);
    for(let i=0;i<N;i++){
      let c=0;
      for(let t=0;t<K;t++)c+=(H[x^(t<<d)^(parity(t)?main:0)]>>i)&1;
      const expected=i<d?counts[base*d+i]:K/2;
      check(c===expected,"literal translate aggregate");
      physical[x*N+i]=c;
      if(!(x&(1<<i))){
        check(((H[x]^H[x^(1<<i)])&(1<<i))===0,"physical row independence");
        rows[i]+=(H[x]>>i)&1;edges++;
      }
    }
  }
  let occupiedFull=0,vacant=0,faces=0,nonmiddle=0,mixedNonmiddle=0,coveredVacant=0;
  for(let x=0;x<V;x++)for(let i=0;i<N;i++)if(!(x&(1<<i)))for(let j=0;j<i;j++)if(!(x&(1<<j))){
    const xi=x^(1<<i),xj=x^(1<<j);
    const w=((H[x]>>i)&1)+((H[xj]>>i)&1)+((H[x]>>j)&1)+((H[xi]>>j)&1);
    occupiedFull+=+(w===4);vacant+=+(w===0);faces++;
    if((x>>d)>=q)coveredVacant+=+(w===0);
    const D=physical[x*N+i]+physical[xj*N+i]+physical[x*N+j]+physical[xi*N+j]-2*K;
    check(Math.abs(D)<=1,"only unit load defects");
    if(D){nonmiddle++;if(i>=d)mixedNonmiddle++;}
  }
  check(rows.every(w=>w===V/4),"exactly half of every direction");
  check(occupiedFull===0&&coveredVacant===0&&mixedNonmiddle===0,"square-free and covered-bank geometry");
  check(vacant*32===nx*ny*V,"positive bank gives exact vacancy");
  return {d,K,ambient:N,distinctTranslations:K,physicalEdges:edges,geometricSquares:faces,
    full:occupiedFull,empty:vacant,nonmiddle,mixedNonmiddle,retainedPerDirection:V/4};
}

function exactTails() {
  const output=[];
  for(const [d,K] of [[33,16],[129,32],[513,128],[1025,256],[2049,512]]){
    let bin=1n,numerator=0n,clipCost=0n;
    const count=d-1,q=K/2;
    for(let h=0;h<=count;h++){
      const t=Math.abs(count-2*h);
      if(t>q){numerator+=bin;clipCost+=BigInt(t-q)*bin;}
      if(h<count)bin=bin*BigInt(count-h)/BigInt(h+1);
    }
    const den=1n<<BigInt(count),roundBits=60n;
    const rat=r=>Number((r<<roundBits)/den)/2**Number(roundBits);
    check(clipCost*clipCost<=BigInt(count)*den*numerator,"Cauchy clipping cost");
    if(d>=513) {
      const gap=BigInt(d-1-2*K);
      check(gap*den*den>12n*clipCost*clipCost,"positive quantitative distance certificate");
    }
    output.push({d,K,clippedProbabilityFloor60:rat(numerator),meanClippingCostFloor60:rat(clipCost)});
  }
  return output;
}

console.log(JSON.stringify({blocks:blocks(),local:localDifferences(),stacked:[stack(9,16),stack(13,16)],
  exactTails:exactTails()},null,2));
