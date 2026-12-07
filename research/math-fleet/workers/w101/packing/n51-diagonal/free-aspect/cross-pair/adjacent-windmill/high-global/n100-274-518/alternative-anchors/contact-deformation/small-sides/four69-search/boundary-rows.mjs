export const enumerate = function bottomRows(ks, side, minK, maxCount, limit, seed, firstCount=5) {
  const labels=ks.filter(k=>k>=minK).sort((a,b)=>b-a),n=labels.length,L=side+1;
  const dp=Array.from({length:n+1},()=>Array.from({length:maxCount+1},()=>0n));dp[n][0]=1n;
  const bound=(1n<<BigInt(L))-1n;for(let i=n-1;i>=0;i--){dp[i][0]=1n;for(let c=1;c<=maxCount;c++)dp[i][c]=(dp[i+1][c]|dp[i+1][c-1]<<BigInt(labels[i])|dp[i+1][c-1]<<BigInt(labels[i]+1))&bound;}
  const results=[],cur=[];let state=seed>>>0,nodes=0,capped=false;
  const rnd=()=>{state=(Math.imul(1664525,state)+1013904223)>>>0;return state/4294967296;};
  function dfs(i,w,c){nodes++;if(results.length>=limit){capped=true;return;}if(w===0&&c===0){let x=0;const z=cur.map(([k,width])=>{const r=[k,x,0,width,2*k+1-width];x+=width;return r;});results.push(z);return;}if(i===n||w<0||c<=0||!((dp[i][c]>>BigInt(w))&1n))return;
    const todo=[-1,0,1];for(let a=2;a>0;a--){const j=Math.floor(rnd()*(a+1));[todo[a],todo[j]]=[todo[j],todo[a]];}
    for(const t of todo){if(t<0)dfs(i+1,w,c);else if(labels[i]+t<=w){cur.push([labels[i],labels[i]+t]);dfs(i+1,w-labels[i]-t,c-1);cur.pop();}if(capped)return;}
  }
  for(let c=firstCount;c<=maxCount&&!capped;c++)dfs(0,side,c);
  return {rows:results,nodes,capped};
};
