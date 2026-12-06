import assert from 'node:assert/strict';
import {zeroPeriodCensus} from './word_census.mjs';

function multi(p,baseAge,limit){const tick=(n,b)=>(n>>1n)^(n|(2n*n+BigInt(b))),start=[{n:0n,j:-1},...Array.from({length:baseAge+1},(_,j)=>({n:1n<<BigInt(j),j}))];let visited=0,states=0,tailSteps=0,merges=0,best=-1,witness=null;const raise=(t,z,j)=>{if(t>best){best=t;witness={j,word:z.toString(16)}}};function go(t,z,b,live){visited++;states+=live.length;if(t===p-1){if(!z)return;for(let {n,j} of live){for(let a=t;a<limit;a++){const on=(z>>>(a%p))&1,next=(z>>>((a+1)%p))&1;if(on&&Number(n&1n)===next){raise(a,z,j);break}n=tick(n,on);tailSteps++;if(a===limit-1)throw Error("horizon")}}return}
const filtered=[new Map,new Map];for(const {n,j} of live){const x=tick(n,b);for(let bit=0;bit<=1;bit++){const code=z+bit*2**(t+1);if(b&&Number(n&1n)===bit)raise(t,code,j);else if(filtered[bit].has(x))merges++;else filtered[bit].set(x,j)}}
for(let bit=0;bit<=1;bit++)if(filtered[bit].size)go(t+1,z+bit*2**(t+1),bit,[...filtered[bit]].map(([n,j])=>({n,j})))}
go(0,0,0,start);go(0,1,1,start);return{p,baseAge,visited,states,tailSteps,merges,best,witness}}

const periods=[];
let fixedCases=0,represented=0,independentNodes=0;
for(let p=1;p<=25;p++){
  const empty=zeroPeriodCensus(p,0,512);
  assert.equal(empty.unresolved,0);
  const joint=multi(p,empty.latest_hit,512);
  let maximum=empty.latest_hit;
  for(let j=0;j<=empty.latest_hit;j++){
    const row=zeroPeriodCensus(p,1n<<BigInt(j),512);
    assert.equal(row.unresolved,0);
    maximum=Math.max(maximum,row.latest_hit);
    represented+=row.word_count;independentNodes+=row.prefix_nodes;fixedCases++;
  }
  assert.equal(joint.best,maximum);
  periods.push(joint);
}
assert.equal(Math.max(...periods.map(r=>r.best)),211);
console.log(JSON.stringify({fixedCases,represented,independentNodes,periods},null,2));
