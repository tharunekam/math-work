'use strict';
// Exact edge-boundary states for the tree of modular hexagons.
const unavailable = Infinity;
const prefix = [
  [0,4,6,8,10,11,12], [1,4,6,8,10,11,12],
  [1,4,6,8,10,11,12], [2,5,7,9,10,12,13],
  ...Array.from({length:8}, () => [unavailable,3,5,7,9,10,12]),
  ...Array.from({length:4}, () => [unavailable,unavailable,4,6,8,9,10])
];
const bits = Array.from({length:16}, (_,s) => [s>>3,(s>>2)&1,(s>>1)&1,s&1]);
const id = (a,b,x,y) => 8*a+4*b+2*x+y;
function value(state,k) {
  if(k<7) return prefix[state][k];
  const periods=Math.floor((k-3)/4);
  return prefix[state][k-4*periods]+6*periods;
}
const choices=bits.map(([a,b,x,y]) => bits.map(([c,d,e,f]) => ({
  left:id(c,d,b,e), right:id(e,f,d,a), selected:a+b,
  covered:Number(Boolean(a||b||x||f))+Number(Boolean(a||b||y||c))
})));
function assert(test,why){if(!test)throw Error(why);}
function verifyHexagons(){
  // Lower bound. Reduce either large child size by four.
  for (let s=0;s<16;s++) for(const q of choices[s]) {
    for(let i=0;i<=6;i++)for(let j=0;j<=6;j++)
      assert(value(s,q.selected+i+j)<=q.covered+value(q.left,i)+value(q.right,j),'subsolution');
  }
  // Realizations at bounded sizes. The initial states describe an empty branch.
  const K=33;
  let old=bits.map(([a,b,x,y])=>Array.from({length:K+1},(_,k)=>!a&&!b&&k===0?x+y:Infinity));
  let rounds=0;
  for(;rounds<100;rounds++){
    const next=bits.map(()=>Array(K+1).fill(Infinity));
    for(let s=0;s<16;s++)for(const q of choices[s])
      for(let i=0;i+q.selected<=K;i++)for(let j=0;i+j+q.selected<=K;j++){
        const k=i+j+q.selected;
        next[s][k]=Math.min(next[s][k],q.covered+old[q.left][i]+old[q.right][j]);
      }
    if(next.every((r,s)=>r.every((v,k)=>v===old[s][k])))break;
    old=next;
  }
  assert(rounds<100,'height did not stabilize');
  for(let s=0;s<16;s++)for(let k=0;k<=K;k++)assert(old[s][k]===value(s,k),'attainment');
  // A pilot equality extends by adding any multiple of four to its larger child.
  // Same-size dependencies must have an earlier witness in this pass order.
  for(let k=30;k<=33;k++){
    const attained=new Set();
    for(let round=0;round<16;round++)for(let s=0;s<16;s++)for(const q of choices[s]){
      for(let i=0;i<=k-q.selected;i++){
        const j=k-i-q.selected;
        if(Math.max(i,j)<12 || i===k&&!attained.has(q.left) || j===k&&!attained.has(q.right))continue;
        if(q.covered+value(q.left,i)+value(q.right,j)===value(s,k))attained.add(s);
      }
    }
    assert(attained.size===16,'periodic attainment');
  }
  return rounds;
}
function productBounds(K){
  const f=Array.from({length:K+1},(_,k)=>value(0,k));
  const first=Array.from({length:f[K]+1},(_,i)=>f.findIndex(v=>v>=i));
  const best=Array(K+1).fill(Infinity),rows=[0];
  let count=0;
  function visit(area,cap,fixed){
    const length=rows.length-1;
    if(area){
      let cost=fixed;
      for(let i=length+1;i<=f[length];i++)cost+=rows[first[i]];
      best[area]=Math.min(best[area],cost);
      count++;
    }
    for(let v=1;v<=Math.min(cap,K-area);v++){
      rows.push(v);
      const i=length+1;
      visit(area+v,v,fixed+Math.max(f[v],rows[first[i]]));
      rows.pop();
    }
  }
  visit(0,K,0);
  return {best,count};
}
if(require.main===module){
 const rounds=verifyHexagons(),{best,count}=productBounds(56);
 assert(count===3511687,'number of partitions');
 for(let k=1;k<=56;k++)assert(best[k]*2>=5*k && (k>26 || best[k]>=3*k),'product expansion');
 console.log(JSON.stringify({rounds,count,profile:best.slice(1)}));
}
module.exports={value,verifyHexagons,productBounds};
