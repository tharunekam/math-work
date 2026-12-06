import assert from 'node:assert/strict';
function searchSparse(p,z,r,maxTicks=2000){const word=Array.from({length:p},(_,j)=>Boolean((z>>j)&1));let nodes=0,worst=0,updates=0,maxPosition=-1,open=0;function go(n,low,left){let x=n,t=0;nodes++;while(t<=maxTicks){const b=word[t%p],a=word[(t+1)%p];if(b&&((x&1n)===1n)===a)break;x=(x>>1n)^(x|(2n*x+BigInt(b)));updates++;t++}if(t>maxTicks){open++;return}worst=Math.max(worst,t);if(left===0)return;for(let j=low;j<=t;j++){maxPosition=Math.max(maxPosition,j);go(n+(1n<<BigInt(j)),j+1,left-1)}}go(0n,0,r);return{nodes,worst,updates,maxPosition,open}}
const output=[];
for(let p=1;p<=9;p++){
  let totals={p,words:0,nodes:0,updates:0,worst:0,open:0};
  for(let z=1;z<2**p;z++){
    const r=searchSparse(p,z,3);
    assert.equal(r.open,0);
    totals.words++;totals.nodes+=r.nodes;totals.updates+=r.updates;
    totals.worst=Math.max(totals.worst,r.worst);totals.open+=r.open;
  }
  output.push(totals);
}
console.log(JSON.stringify(output,null,2));
