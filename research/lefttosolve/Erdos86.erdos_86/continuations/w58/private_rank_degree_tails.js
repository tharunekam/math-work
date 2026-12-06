'use strict';
const assert=require('node:assert/strict');
function pop(x){let s=0;while(x){s++;x&=x-1;}return s;}
function allSubspaces(n){
  const s=new Map([['0',[0]]]);for(const v of s.values())for(let t=1;t<1<<n;t++){
    const a=[...new Set(v.concat(v.map(u=>u^t)))].sort((x,y)=>x-y);
    s.set(a.join(','),a);
  }
  return [...s.values()];
}
function scan(n){
  const N=1<<n,V=Array.from({length:N},(_,k)=>k),I=V.slice(0,n),idx=I.map(()=>Array(N));
  let count=0;
  for(const i of I)for(const x of V)if(!(x>>i&1))idx[i][x]=idx[i][x^(1<<i)]=count++;
  const squares=[];
  for(const i of I)for(const j of I.slice(i+1))for(const x of V)if(!(x>>i&1)&&!(x>>j&1))
    squares.push([idx[i][x],idx[j][x],idx[i][x^(1<<j)],idx[j][x^(1<<i)]].reduce((s,k)=>s|(1<<k),0));
  const spaces=allSubspaces(n).map(W=>{
    const sig=x=>W.map(c=>pop(c&x)%2).join('');
    const fibers={},classes={};V.forEach(x=>(fibers[sig(x)]||=[]).push(x));I.forEach(i=>(classes[sig(1<<i)]||=[]).push(i));
    return {cells:Object.values(fibers),groups:Object.values(classes),d:Math.log2(W.length)};
  });
  let graphs=0,fiberClassChecks=0,rankOneVarianceChecks=0,markedMoments=0;
  for(let h=0;h<(1<<count);h++){
    if(squares.some(s=>(h&s)===s))continue;graphs++;
    const rows=idx.map(v=>v.map(e=>h>>e&1));
    const r=Math.max(...rows.map(f=>n-Math.log2(V.filter(z=>V.every(x=>f[x]===f[x^z])).length)));
    const twiceC=r<=1?1:2; // C0=C1=1/2 and the exact C2 is one.
    for(const W of spaces)for(const cell of W.cells)for(const group of W.groups){
      const sum=group.reduce((k,i)=>k+Math.max(0,2*cell.reduce((a,x)=>a+rows[i][x],0)-cell.length),0);
      assert.ok(sum<=cell.length*twiceC);fiberClassChecks++;
    }
    for(const weight of [I.map(()=>1),I.map(i=>i+1),I.map(i=>+(i>0))]){
      const T=weight.reduce((s,b)=>s+b,0),large=Math.max(...weight);
      const mass=V.map(x=>I.reduce((a,i)=>a+weight[i]*rows[i][x],0)),total=mass.reduce((s,a)=>s+a,0);
      if(r<=1){
        const sumSq=mass.reduce((s,a)=>s+a*a,0);
        assert.ok(4*(N*sumSq-total**2)<=N*N*weight.reduce((s,w)=>s+w*w,0));
        rankOneVarianceChecks++;
      }
      for(let k=0;k<=4;k++){
        const lhs=2*mass.reduce((s,a)=>s+a**(k+1),0);
        const rhs=(T+(2**(r*k))*twiceC*large)*mass.reduce((s,a)=>s+a**k,0);
        assert.ok(lhs<=rhs);markedMoments++;
      }
    }
  }
  return {n,graphs,spaces:spaces.length,fiberClassChecks,rankOneVarianceChecks,markedMoments};
}
function example(n,rank){
  const V=Array.from({length:1<<n},(_,x)=>x),axes=Array.from({length:n},(_,x)=>x);
  // Every row flips across every earlier axis except possibly one common gate;
  // its occupied support lies in a private affine parity halfspace.
  const rows=axes.map(i=>V.map(x=>{
    const earlier=x&((1<<i)-1);
    const ok=!(pop(earlier)%2);
    if(rank===1)return +ok;
    return +(ok&&(i===n-1||!(x>>(n-1)&1)));
  }));
  for(const i of axes)for(const j of axes.slice(i+1))for(const x of V)
    assert.ok(!(rows[i][x]&&rows[j][x]&&rows[i][x^(1<<j)]&&rows[j][x^(1<<i)]));
  const weights=axes.map((_,i)=>1+(i%3)),T=weights.reduce((s,w)=>s+w),large=Math.max(...weights);
  const d=V.map(x=>BigInt(axes.reduce((s,i)=>s+weights[i]*rows[i][x],0)));
  let prev=BigInt(V.length),checks=0;
  for(let k=0;k<8;k++){
    const next=d.reduce((s,z)=>s+z**BigInt(k+1),0n);
    assert.ok(2n*next<=BigInt(T+2**(rank*k)*large*(rank===1?1:2))*prev);
    prev=next;checks++;
  }
  return {n,rank,moments:checks};
}
const exhaustive=[2,3].map(scan),larger=[example(9,1),example(12,2)];
process.stdout.write(JSON.stringify({exhaustive,larger},null,2)+'\n');
