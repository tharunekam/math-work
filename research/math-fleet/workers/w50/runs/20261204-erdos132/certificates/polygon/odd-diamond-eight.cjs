const N=6;function red(a){for(let i=a.length-1;i>=N;i--){const v=a[i]||0;for(let j=0;j<N;j++)a[i-N+j]=(a[i-N+j]||0)-v;}return Array.from({length:N},(_,i)=>a[i]||0);}
const add=(a,b)=>a.map((v,i)=>v+b[i]),sub=(a,b)=>a.map((v,i)=>v-b[i]),neg=a=>a.map(v=>-v);
function mul(a,b){const c=Array(2*N-1).fill(0);for(let i=0;i<N;i++)for(let j=0;j<N;j++)c[i+j]+=a[i]*b[j];return red(c);}
function pow(k){const a=Array((k%7+7)%7+1).fill(0);a[a.length-1]=1;return red(a);}
const one=pow(0),tr=k=>add(pow(k),pow(-k)),eq=(a,b)=>a.every((v,i)=>v===b[i]);
const p=add(tr(1),tr(2)),q=neg(tr(2));
const value=(t,j)=>sub(add(one,mul(t,t)),mul(t,tr(j)));
const pairs=[];for(let i=0;i<7;i++)for(let j=0;j<7;j++)if(eq(value(p,i),value(q,j)))pairs.push([i,j]);
const expect=[[1,1],[1,6],[2,3],[2,4],[5,3],[5,4],[6,1],[6,6]];
if(JSON.stringify(pairs)!==JSON.stringify(expect))throw Error('unexpected spectrum');
const poly=(a,b)=>a**3+a*a*b-2*a*b*b-b**3;
const signs=[[6,5],[5,4],[-1,2],[-2,5]].map(([a,b])=>[a,b,Math.sign(poly(a,b))]);
const result={observerP:p,observerQ:q,pairs,endpointSigns:signs};
console.log(JSON.stringify(result,null,2));
