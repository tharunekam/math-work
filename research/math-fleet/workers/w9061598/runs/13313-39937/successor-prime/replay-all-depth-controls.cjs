"use strict";
const assert=require("node:assert/strict");
function checkSmallPaths() {
  let roots=0,states=0,longest=0;
  for (let n=3;n<=1501;n+=2) {
    for (let q=3;q<=n;q+=2) {
      if(n%q!==0)continue;
      roots++;
      const queue=[[q,n/q,0,0]];
      while(queue.length) {
        const [t,h,k,depth]=queue.pop();
        if (!(k<h && n+k===h*t && (h+k)*(t-1)<2*n)) throw Error("invariant");
        states++;longest=Math.max(longest,depth);
        for(let s=3;s<t;s+=2) {
          if((t+1)%s!==0)continue;
          const d=(t+1)/s;
          if(d<2)throw Error("quotient");
          queue.push([s,h*d,k+h,depth+1]);
        }
      }
    }
  }
  return {roots,states,longest};
}
const result=checkSmallPaths();
assert.deepEqual(result,{"roots":2572,"states":18258,"longest":9});
console.log(result);
