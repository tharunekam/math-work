'use strict';
const assert=require('node:assert/strict');
function parity(x){let a=0;while(x){a^=1;x&=x-1;}return a;}
function vectors(n,q,cb,prefix=[]){
  if(prefix.length===n){cb([...prefix]);return;}
  for(let j=0;j<q;j++){prefix.push(j);vectors(n,q,cb,prefix);prefix.pop();}
}
function dimension(rows){
  const pivots={};let d=0;
  for(let x of rows)while(x){
    const b=31-Math.clz32(x);
    if(pivots[b])x^=pivots[b];else {pivots[b]=x;d++;break;}
  }
  return d;
}
function holds(n){
  const N=1<<n,axes=Array.from({length:n},(_,i)=>i);
  const fun=axes.map(i=>Array.from({length:N},(_,a)=>{
    const k=a>>1,chi=(k&((1<<i)-1))|((k>>i)<<(i+1)),b=a&1;
    return {chi,b,p:chi?1:2*b,bit:x=>parity(x&chi)^b};
  }));
  const pairs=[];let pairTables=0;
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const grid=fun[i].map(a=>fun[j].map(b=>{
      const hist=[0,0,0,0,0,0];
      for(let x=0;x<N;x++){
        const A=a.bit(x)+a.bit(x^(1<<j)),B=b.bit(x)+b.bit(x^(1<<i));
        const k=A+B,k0=k<2?k:k===2?(A===1?2:3):k+1;
        hist[k0]++;
      }
      pairTables++;
      const free=!hist[5];
      if(free){
        let v=0;
        if(!a.p&&!b.p)v=2;
        if(!a.p&&b.p===1)v=1-(b.chi>>i&1);
        if(!b.p&&a.p===1)v=1-(a.chi>>j&1);
        assert.equal(hist[0]*2,N*v);
        if(a.p===1&&b.p===1){
          const t=(a.chi>>j&1)+(b.chi>>i&1);
          assert.equal(hist[2],t===2?N:0);
          assert.equal(hist[3],t===0?N:0);
          assert.equal(hist[1],t===1?N/2:0);
          assert.equal(hist[4],t===1?N/2:0);
        }
      }
      return {free,v:2*hist[0]/N};
    }));
    pairs.push({i,j,grid});
  }
  const realized=new Map();let freeGraphs=0,rankTests=0;
  vectors(n,N,ids=>{
    const row=ids.map((a,i)=>fun[i][a]),p=row.map(z=>z.p),v=[];
    for(const {i,j,grid}of pairs){
      const h=grid[ids[i]][ids[j]];
      if(!h.free)return;v.push(h.v);
    }
    freeGraphs++;const key=p.join('')+'|'+v.join('');realized.set(key,{p,v});
    const unique=new Map();
    row.forEach(x=>{if(x.chi)unique.set(x.chi,(unique.get(x.chi)||0)+1);});
    const chars=[...unique.keys()];for(const c of unique.values())assert.ok(c<=2);
    for(let set=0;set<1<<chars.length;set++){
      const S=chars.filter((_,j)=>set>>j&1);
      assert.ok(S.length<=(dimension(S)+1)**2);rankTests++;
    }
  });
  const predicted=new Set();
  vectors(n,3,p=>{
    if(p.filter(z=>z===2).length>1)return;
    const cross=pairs.filter(({i,j})=>p[i]+p[j]===1);
    for(let mask=0;mask<1<<cross.length;mask++){
      if(!p.includes(2)&&p.filter(q=>q===1).length===1&&mask+1===(1<<cross.length))continue;
      let at=0;const v=pairs.map(({i,j})=>p[i]===0&&p[j]===0?2:p[i]+p[j]===1?(mask>>at++&1):0);
      predicted.add(p.join('')+'|'+v.join(''));
    }
  });
  assert.deepEqual([...predicted].sort(),[...realized.keys()].sort());
  let priceTests=0;
  vectors(n,3,w=>{
    const T=w.reduce((s,x)=>s+x,0);if(!T)return;
    let best=0;
    for(const {p,v}of realized.values()){
      let num=2*T*p.reduce((s,z,i)=>s+w[i]*z,0);
      pairs.forEach(({i,j},k)=>num+=2*w[i]*w[j]*v[k]);
      assert.ok(num<=2*T*(T+Math.max(...w)));best=Math.max(best,num);priceTests++;
    }
    assert.equal(best,2*T*(T+Math.max(...w)));
  });
  return {n,freeGraphs,profiles:realized.size,pairTables,rankTests,weightedPriceTests:priceTests};
}
function commonTable(n,num,den,part){
  const A=[];
  for(let t=0;t<n;t++)A.push(Array.from({length:t+1},(_,k)=>{
    const a=part*num*(t+1),b=den*num*(t+1),z=den*den*k;
    if(Math.abs(z-a)<=2*den*den||Math.abs(z-b)<=2*den*den)return 0;
    return z<a?1-(t&1):z<b?1-(k&1):0;
  }));
  let pairs=0;
  for(let t=0;t<n-1;t++)for(let k=0;k<=t;k++)for(let l=k;l<=t;l++){
    assert.ok(!(A[t][k]&&A[t+1][k]&&A[t][l]&&A[t+1][l+1]));pairs++;
  }
  return pairs;
}
const dimensions=[2,3,4].map(holds);let guardedPairs=0;
for(const n of [8,25,64])for(let q=0;q<=4;q++)for(let b=0;b<=4;b++)guardedPairs+=commonTable(n,q,4,b);
process.stdout.write(JSON.stringify({dimensions,commonOrderedGuardedPairs:guardedPairs},null,2)+'\n');
