"use strict";
const assert=require("node:assert/strict");
const cert=require("./fourth-power-color.json");
const cap=1000000, maxY=1980;
function phi(y){
  let q=y,ans=y;
  for(let p=2;p*p<=q;p++)if(q%p===0){ans-=ans/p;while(q%p===0)q/=p;}
  return q===1?ans:ans-ans/q;
}
const weights=Array.from({length:maxY},(_,i)=>(i+1)*phi(i+1));
function positive(c){
  let triangles=0n,base=0n;
  for(let z=1;z*(z+1)/2<=cap;z++)triangles|=1n<<BigInt(z*(z+1)/2);
  const clip=(1n<<BigInt(cap+1))-1n;
  for(const w of weights)if(w<cap)base|=(triangles<<BigInt(w))&clip;
  let red=0n,blue=0n;for(let x=0;x**4<cap;x++){
    const side=(base<<BigInt(x**4))&clip;
    if((c.redMask>>>x)&1)red|=side;else blue|=side;
  }
  const region=clip^((1n<<BigInt(c.lo))-1n);
  assert.equal(region&~(red&blue),1n<<BigInt(c.exception));
  assert.equal(c.hi-c.lo,c.coverCount);
  return {lo:c.lo,hi:cap,onlyOmission:c.exception,covered:c.coverCount};
}
function xMask(n){
  let mask=0;for(let x=0;x**4<n;x++)for(const w of weights){
    const t=n-x**4-w;if(t<1)continue;
    const d=8*t+1,u=Math.floor(Math.sqrt(d));
    if(u*u===d){mask|=1<<x;break;}
  }
  return mask>>>0;
}
function verifyTree(node,state,edges,tally){
  tally.nodes++;
  for(;;){
    let changed=false;
    for(const [i,edge] of edges.entries()){
      for(const color of [0,1]){
        if(edge.some(x=>state[x]===color))continue;
        const free=edge.filter(x=>state[x]===-1);
        if(free.length===0){
          assert.deepEqual(node.why,[i,color]);tally.leaves++;return;
        }
        if(free.length===1){state[free[0]]=color;changed=true;}
      }
    }
    if(!changed)break;
  }
  const b=node.bit;
  assert(Number.isInteger(b)&&b>=0&&b<32);assert.equal(state[b],-1);
  const left=state.slice();left[b]=0;
  const right=state.slice();right[b]=1;
  verifyTree(node.left,left,edges,tally);
  verifyTree(node.right,right,edges,tally);
}
function main(c=cert){
  assert.equal(c.hi,cap);assert.equal(c.negativeStart+1,c.lo);
  const coverage=positive(c);
  const edges=c.counterexamples.map(({n,m})=>{
    assert(c.negativeStart<=n&&n<=c.hi&&n!==c.exception);
    assert.equal(xMask(n),m);
    return Array.from({length:32},(_,i)=>i).filter(i=>(m>>>i)&1);
  });
  // The constraints are invariant under exchanging the two colors.
  const state=new Int8Array(32).fill(-1);state[0]=0;
  const tally={nodes:0,leaves:0};verifyTree(c.refutation,state,edges,tally);
  return {coverage,redMask:c.redMask,negativeStart:c.negativeStart,
    integers:edges.length,branchNodes:tally.nodes,contradictoryLeaves:tally.leaves};
}
if(require.main===module)process.stdout.write(JSON.stringify(main(),null,2)+"\n");
module.exports=main;
