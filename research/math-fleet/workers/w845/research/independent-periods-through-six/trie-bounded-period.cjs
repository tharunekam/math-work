'use strict';
function search(cap, horizon, first, stop, collectAt=null) {
  let period = 1;
  for (let d=2; d<=cap; ++d) {
    let a=period,b=d;while(b){const c=a%b;a=b;b=c;}period=period/a*d;
  }
  const patterns=[], seen=new Set();
  for(let d=1;d<=cap;++d) for(let bits=0;bits<2**(d-1);++bits) {
    const w=[1,...Array.from({length:d-1},(_,i)=>(bits>>i&1)?-1:1)];
    const cycle=Array.from({length:period},(_,i)=>w[i%d]).join(',');
    if(!seen.has(cycle)){patterns.push(w);seen.add(cycle);}
  }
  const M=patterns.length, maxDepth=Math.floor(horizon/2);
  if(!(0<=first && first<stop && stop<=M && Number.isSafeInteger(M**7)))throw Error('range or catalogue');
  const nodes=[];
  function newNode(code) {const id=nodes.length;nodes.push({count:0,pattern:code,children:[-1,-1]});return id;}
  function rootFor(codes){
    const root=newNode(codes[0]);
    for(const code of codes) {
      const w=patterns[code];let here=root;nodes[here].count++;
      for(let j=1;j<=maxDepth;++j) {
        const k=w[j%w.length]>0?1:0;
        if(nodes[here].children[k]<0)nodes[here].children[k]=newNode(code);
        here=nodes[here].children[k];++nodes[here].count;
      }
    }
    return root;
  }
  const root=rootFor(patterns.map((_,i)=>i)), active=new Int32Array(10).fill(root);
  const g=Array.from({length:10},()=>new Int32Array(horizon+1));
  const a=Array.from({length:10},()=>new Int8Array(horizon+1));
  for(let w=1;w<=9;++w){a[w][0]=1;g[w][0]=1;}
  const unsigned=new Float64Array(horizon+1);unsigned[0]=1;
  for(let w=2;w<=9;++w)for(let i=w;i<=horizon;++i)unsigned[i]+=unsigned[i-w];
  if(unsigned.reduce((a,b)=>a+b,0)>=0x7fffffff)throw Error('coefficient exactness');
  const at=Array.from({length:horizon+1},(_,n)=>Array.from({length:8},(_,i)=>i+2).filter(w=>n%w===0));
  const prefixes=Array(horizon+1).fill(0);
  let high=0,best=null,actualStates=0; const elites=[];
  function layer(n,mult){
    if(n>horizon)return;
    ++actualStates;
    const baseline=new Int32Array(10);
    for(let w=2;w<=9;++w){
      let v=baseline[w-1];
      for(let t=n-w,j=1;t>0;t-=w,++j)v+=a[w][j]*g[w-1][t];
      baseline[w]=v;
    }
    let fixed=baseline[9];
    for(let j=1;j<n;++j)fixed+=a[1][j]*g[9][n-j];
    const weights=at[n];
    function choose(i,delta,weight){
      // Unexposed signs from the remaining higher rows and the unrestricted host each have absolute value one.
      if(Math.abs(fixed+delta)>weights.length-i+2)return;
      if(i<weights.length) {
        const w=weights[i],here=active[w],v=nodes[here];
        for(let k=0;k<=1;++k) {
          const child=v.children[k];if(child<0)continue;
          active[w]=child;const sign=2*k-1;a[w][n/w]=sign;
          const next=nodes[child].count===v.count?weight:weight/v.count*nodes[child].count;
          choose(i+1,delta+sign,next);
        }
        active[w]=here;return;
      }
      let add=0;
      for(let w=2;w<=9;++w){if(n%w===0)add+=a[w][n/w];g[w][n]=baseline[w]+add;}
      for(const sign of [-1,1])if(Math.abs(fixed+delta+sign)<=1) {
        a[1][n]=sign;prefixes[n]+=weight;
        if(!Number.isSafeInteger(prefixes[n]))throw Error('prefix count overflow');
        if(n>high){high=n;best={host:Array.from(a[1].slice(0,n+1),z=>z===1?'+':'-').join(''),higher:Array.from(active.slice(2),v=>patterns[nodes[v].pattern])};}
        if(n===collectAt){const host=Array.from(a[1].slice(0,n+1),v=>v===1?'+':'-').join('');
const opts=Array.from({length:8},(_,i)=>{const w=i+2;return patterns.map((p,id)=>[p,id]).filter(([p,id])=>(w!==2||id===nodes[active[2]].pattern)&&Array.from({length:Math.floor(n/w)},(_,j)=>p[(j+1)%p.length]===a[w][j+1]).every(Boolean)).map(x=>x[1]);});
let z=0;function list(i,r){if(i===8){elites.push({r,host});z++;return;}for(const c of opts[i])list(i+1,[...r,c]);}list(0,[]);if(z!==weight)throw Error('matching multiplicity');
}else layer(n+1,weight);
      }
    }
    choose(0,0,mult);
  }
  for(let i=first;i<stop;++i){active[2]=rootFor([i]);prefixes[0]+=M**7;layer(1,M**7);}
  const counts=prefixes.slice(0,high+2);
  return {K:cap,H:horizon,first,last:stop,patterns,configs:prefixes[0],high,weightedSuccessfulPrefixes:counts,visits:counts.slice(1).reduce((x,y)=>x+y,0),actualStates,best,...(collectAt===null?{}:{elites})};
}
module.exports={search};
if(require.main===module)console.log(JSON.stringify(search(...process.argv.slice(2).map(Number)),null,2));
