'use strict';
function create(n){
  const V=Array.from({length:n},(_,i)=>i),N=1<<n,pc=new Uint8Array(N),idx=x=>31-Math.clz32(x),dst=V.map(()=>[[],[],[]]);
  for(let m=1;m<N;m++)pc[m]=1+pc[m&(m-1)];
  for(let x of V)for(let m=1;m<N;m++)if(!(m&(1<<x))&&pc[m]>=4&&pc[m]<=6)dst[x][pc[m]-4].push(m);
  function prepare(word,B){
    if(word.length!==n*(n-1)*(n-2)/6)throw Error('word length');
    const link=V.map(()=>new Uint16Array(n));let at=0;
    for(let x of V)for(let y=x+1;y<n;y++)for(let z=y+1;z<n;z++){
      if(word.charCodeAt(at++)===49){link[x][y]|=1<<z;link[x][z]|=1<<y;link[y][x]|=1<<z;link[y][z]|=1<<x;link[z][x]|=1<<y;link[z][y]|=1<<x;}
    }
    const domain=V.map(()=>Array.from({length:3},()=>Array.from({length:B+1},()=>[])));
    for(let x of V){
      const cost=new Uint8Array(1<<(n-1)),bit=x=>x&-x;
      const left=(1<<x)-1,right=~left;
      for(let s=1;s<cost.length;s++){const l=bit(s),t=s^l,i=idx(l),row=t&left|(t&right)<<1;
        cost[s]=cost[t]+pc[link[x][i+(i>=x)]&row];
        if(cost[s]<=B&&pc[s]>=4&&pc[s]<=6)domain[x][pc[s]-4][cost[s]].push(s&left|(s&right)<<1);
      }
    }return domain;
  }
  function fourHigh(D,B){
    const a=[];for(let c=0;c<=B;c++)for(let v of V)for(let m of D[v][2][c])a.push({v,m,c});
    let choices=0;const chosen=[];
    function dfs(i,b){
      if(chosen.length===4)return chosen.map(x=>[x.v,x.m,x.c]);
      for(let j=i;j<a.length;j++){
        const x=a[j];if(x.c*(4-chosen.length)>b)break;
        if(chosen.some(y=>y.v===x.v||((x.m>>y.v&1)&&(y.m>>x.v&1))))continue;
        choices++;chosen.push(x);let s=dfs(j+1,b-x.c);if(s)return s;chosen.pop();
      }return null;
    }
    return {rows:dfs(0,B),choices};
  }
  function tournament(D,B){
    const vs=V.map(v=>({v,by:D[v][2],costs:new Map()}));const inf=B+1;
    function min(q,ban){
      if(q.costs.has(ban))return q.costs.get(ban);
      for(let c=0;c<=B;c++){let m=q.by[c].find(m=>(m&ban)===0);if(m!==undefined){const hit=[c,m];q.costs.set(ban,hit);return hit;}}
      const no=[inf,0];q.costs.set(ban,no);return no;
    }
    vs.forEach(q=>q.lo=min(q,0)[0]);vs.sort((a,b)=>a.lo-b.lo||a.v-b.v);
    let groups=0,states=0;
    for(let i=0;i+3<n;i++)for(let j=i+1;j+2<n;j++)for(let k=j+1;k+1<n;k++)for(let l=k+1;l<n;l++){
      const qs=[vs[i],vs[j],vs[k],vs[l]],cost=qs.reduce((a,q)=>a+q.lo,0);if(cost>B)break;groups++;
      const cache=qs.map((q,u)=>Array.from({length:8},(_,z)=>{let b=0,t=0;for(let y=0;y<4;y++)if(y!==u){if(z>>t&1)b|=1<<qs[y].v;t++;}return min(q,b);}));
      for(const z of tournaments){states++;let total=0,ans=[];for(let u=0;u<4;u++){let [c,m]=cache[u][z[u]];total+=c;if(total>B)break;ans.push([qs[u].v,m,c]);}if(total<=B)return {rows:ans,groups,states};}
    }return {rows:null,groups,states};
  }
  const tournaments=Array.from({length:64},(_,code)=>{const source=[0,0,0,0];let t=0;for(let u=0;u<4;u++)for(let v=u+1;v<4;v++){if(code>>(t++)&1)source[u]|=1<<(v-1);else source[v]|=1<<u;}return source;});
  return {prepare,fourHigh,tournament,V,pc,idx};
}
module.exports=create;
