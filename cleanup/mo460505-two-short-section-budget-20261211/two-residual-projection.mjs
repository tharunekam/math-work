// Exact enumeration for two allowed residual projective points.
const mod=x=>x%3;
const digits=(n,k)=>Array.from({length:k},(_,i)=>Math.floor(n/3**(k-i-1))%3);
const P=Array.from({length:27},(_,i)=>digits(i,3)).filter(v=>v.find(x=>x!==0)===1);
const M=Array.from({length:729},(_,i)=>digits(i,6));
const V=M.map(m=>P.map(p=>3*mod(m[0]*p[0]+m[1]*p[1]+m[2]*p[2])+mod(m[3]*p[0]+m[4]*p[1]+m[5]*p[2])));
const K=Array.from({length:729},()=>new Int8Array(729).fill(-1));
for(let i=0;i<729;i++)for(let j=i+1;j<729;j++){
  const eq=P.map((_,p)=>p).filter(p=>V[i][p]===V[j][p]);
  if(eq.length===1)K[i][j]=K[j][i]=eq[0];
}
const fixed=M.findIndex(m=>m.join(',')==='1,0,0,0,1,0');
const off=(a,b)=>Math.floor(a/3)!==Math.floor(b/3)&&a%3!==b%3;
function triple(a,b,c){
  const p=K[a][b],q=K[a][c],r=K[b][c];
  if(Math.min(p,q,r)<0)return -1;
  return ((!off(V[a][p],V[c][p]))<<p)|((!off(V[a][q],V[b][q]))<<q)|((!off(V[b][r],V[a][r]))<<r);
}
const counts=Array(15).fill(0), hist={};
function partition(a,p){
  const h=Array(9).fill(0);for(const u of a)h[V[u][p]]++;
  return h.filter(Boolean).sort((x,y)=>y-x).join('');
}
function dfs(a,c,p,q){
  counts[a.length]++;
  if(a.length>=4){
    const k=a.length+':'+[partition(a,p),partition(a,q)].sort().join('/');
    hist[k]=(hist[k]??0)+1;
  }
  const mask=(1<<p)|(1<<q);
  for(let i=0;i<c.length;i++){
    const u=c[i],next=[];
    for(let j=i+1;j<c.length;j++){
      const v=c[j];
      if(K[u][v]<0)continue;
      if(a.every(w=>{const t=triple(u,v,w);return t>=0&&(t&~mask)===0;}))next.push(v);
    }
    dfs([...a,u],next,p,q);
  }
}
for(let p=0;p<13;p++)for(let q=p+1;q<13;q++){
  const mask=(1<<p)|(1<<q);
  const c=M.map((_,i)=>i).filter(i=>i!==0&&i!==fixed).filter(i=>{const t=triple(0,fixed,i);return t>=0&&(t&~mask)===0;});
  dfs([0,fixed],c,p,q);
}
function check(ok,msg){if(!ok)throw new Error(msg);}
check(JSON.stringify(counts.slice(2,10))===JSON.stringify([78,5940,12600,7440,6240,3024,1008,144])&&counts.slice(10).every(x=>x===0),'tuple counts');
const expected={'4:1111/22':1944,'4:1111/31':1296,'4:1111/4':2340,'4:211/211':2916,'4:211/22':1296,'4:211/31':2160,'4:22/22':648,'5:11111/5':5820,'5:221/32':1440,'5:311/311':180,'6:111111/6':5880,'6:222/33':360,'7:1111111/7':3024,'8:11111111/8':1008,'9:111111111/9':144};
check(Object.keys(hist).length===Object.keys(expected).length&&Object.keys(expected).every(k=>hist[k]===expected[k]),'partition histogram');
// Capacity relaxation: exceptional classes of size 4 cost at least 3 positive-short
// incidences, size >=5 at least their size. Optimize excess binom(m,2)-m.
function excess(cap,max){
  const dp=Array(cap+1).fill(0);
  for(let t=1;t<=cap;t++)for(let m=4;m<=max;m++){
    const cost=m===4?3:m;
    if(cost<=t)dp[t]=Math.max(dp[t],dp[t-cost]+m*(m-3)/2);
  }
  return dp[cap];
}
check(excess(12,5)===10,'two-chart excess');check(excess(10,8)===20,'one-chart excess');
const result={counts,hist,twoChartExcess:excess(12,5),oneChartExcess:excess(10,8)};
console.log(JSON.stringify(result,null,2));
