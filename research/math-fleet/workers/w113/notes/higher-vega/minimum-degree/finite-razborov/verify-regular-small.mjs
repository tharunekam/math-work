function vega(i,c,p){const n=3*i-1,a=3*i-2,b=a-1,N=n+8,sites=Array.from({length:N},(_,i)=>i);const weights=sites.map(j=>j<n?
  3-(j===0||j===2*i-1?2:0)+c*((j===0?1:0)-(j===i-1?1:0)-(j===2*i-1?1:0)):j<n+6?
  ((j-n)%3===2?b:a)-c*+((j-n)%3===1)-p*((j-n)%2):j===n+6?1+p:1-p);
 const edges=[];for(let j=0;j<N;j++)for(let k=0;k<j;k++){let e=j<n?(j-k>=i&&j-k<=2*i-1):k<n?(j<n+6&&(j-n)%3===Math.floor(k/i)):j<n+6?j-k===1||j-k===5:k<n+6?(k-n)%2===j-(n+6):true;if(e)edges.push([k,j]);}
 const positive=sites.filter(j=>weights[j]>0),edgepos=edges.filter(([a,b])=>weights[a]&&weights[b]).map(([a,b])=>[positive.indexOf(a),positive.indexOf(b)]);
 const degree=sites.map(j=>edges.reduce((s,[x,y])=>s+(x===j?weights[y]:y===j?weights[x]:0),0)),A=3*i-2,total=weights.reduce((s,z)=>s+z,0),r=(A+1-p+c)/2;
 const raw=weights.map((w,j)=>j<i||[1,2,4].includes(j-n)?w:j===n+5?r:0),cost=edges.reduce((s,[x,y])=>s+raw[x]*raw[y],0);
 return {i,c,p,sites,weights,degree,edges,positive,edgepos,total,r,raw,cost};
}
function fast(h){const v=h.positive,w=v.map(j=>h.weights[j]),E=h.edgepos,n=v.length,K=h.total,sz=2**n,adj=w.map(()=>0);for(const[i,j]of E){adj[i]|=1<<j;adj[j]|=1<<i}const mass=new Uint32Array(sz),cost=new Uint32Array(sz),cap=Math.max(...w);let best=Infinity,num=0,points=0;const opts=[];for(let m=0;m<sz;m++){if(m){const b=m&-m,j=31-Math.clz32(b),r=m-b;mass[m]=mass[r]+w[j];cost[m]=cost[r]+w[j]*mass[r&adj[j]]}const t=K-2*mass[m];if(t<0||t>2*cap)continue;if(t===0){points++;const c=4*cost[m];if(c<best){best=c;opts.length=0;num=0}if(c===best){num++;if(opts.length<100)opts.push([m,null,0])}continue;}let rem=(sz-1)^m;while(rem){const b=rem&-rem,j=31-Math.clz32(b);rem-=b;if(t>=2*w[j])continue;points++;const c=4*cost[m]+2*t*mass[m&adj[j]];if(c<best){best=c;opts.length=0;num=0}if(c===best){num++;if(opts.length<100)opts.push([m,j,t]);}}}
return{best,points,num,opts};}
const results=[];
for(let i=2;i<=5;i++)for(let c=0;c<=1;c++)for(let p=0;p<=1;p++){
const h=vega(i,c,p),r=fast(h),degree=9*i-6-c-p;
if(!h.positive.every(j=>h.degree[j]===degree)) throw Error('physical weighted degree');
const candidate=4*h.cost;
if(i>=3 && candidate!==r.best)throw Error('upper and minimum');
results.push({index:i,core_deleted:c,pole_deleted:p,total:h.total,regular_degree:degree,minimum_fourfold:r.best,distinct_endpoints:r.points,minimizing_endpoints:r.num});
}
console.log(JSON.stringify(results,null,2));
