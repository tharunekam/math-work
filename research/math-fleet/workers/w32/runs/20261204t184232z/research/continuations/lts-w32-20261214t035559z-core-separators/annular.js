// Exact integer arithmetic; deterministic matching and greedy component coloring.
const experiment = function () {
  const norm=(a,b)=>a*a-a*b+b*b, mod=(a,p)=>((a%p)+p)%p, gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  function matching(P,lower,upper,order){
    const root=Array.from({length:P},(_,i)=>i).find(i=>mod(i*i+i+1,P)===0&&gcd(2*i+1,P)===1), root2=P-1-root;
    if(root===undefined) throw Error("root");
    const groups=Array.from({length:P},()=>[]), B=Math.ceil(Math.sqrt(2*upper*P))+1;
    for(let a=-B;a<=B;a++)for(let b=-B;b<=B;b++){
      const q=norm(a,b);
      if(q<lower*P||q>upper*P||q===0)continue;
      const x=mod(a+b*root,P),y=mod(a+b*root2,P);
      if(x===0||y===0)continue;
      groups[x].push([a,b,y,q]);
    }
    for(const g of groups)g.sort((x,y)=>order===0?x[3]-y[3]||x[0]-y[0]||x[1]-y[1]:Math.abs(x[3]-P)-Math.abs(y[3]-P)||x[0]-y[0]||x[1]-y[1]);
    const match=Array(P).fill(null), used=Array(P).fill(0);let iteration=0;
    function aug(x){for(const e of groups[x]){const y=e[2];if(used[y]===iteration)continue;used[y]=iteration;if(!match[y]||aug(match[y][0])){match[y]=[x,e];return true;}}return false;}
    const xs=Array.from({length:P-1},(_,i)=>i+1).sort((x,y)=>groups[x].length-groups[y].length||x-y);
    for(const x of xs){iteration++;if(!aug(x))return null;}
    const W=match.slice(1).map(m=>m[1].slice(0,2)).sort((x,y)=>x[0]-y[0]||x[1]-y[1]);
    if(new Set(W.map(([a,b])=>mod(a+b*root,P))).size!==P-1||new Set(W.map(([a,b])=>mod(a+b*root2,P))).size!==P-1)throw Error("residues");
    return {W,root,root2};
  }
  function optimize(W){
    const m=W.length,n=m/2, edges=new Map();
    for(let i=0;i<m;i++)for(let j=i+1;j<m;j++){const q=norm(W[i][0]-W[j][0],W[i][1]-W[j][1]);let e=edges.get(q);if(!e)edges.set(q,e=[]);e.push(i*m+j);}
    const labels=[...edges.keys()], cap=(1n<<BigInt(n+1))-1n;
    function greedy(order){
      let p=Int32Array.from({length:m},(_,i)=>i),s=new Int32Array(m).fill(1);
      const find=(a)=>{while(p[a]!==a)a=p[a];return a;};
      const deleted=[];
      for(const q of order){
        const changes=[];
        for(const e of edges.get(q)){let a=find(Math.floor(e/m)),b=find(e%m);if(a===b)continue;if(s[a]<s[b])[a,b]=[b,a];changes.push([b,a,s[a]]);p[b]=a;s[a]+=s[b];}
        let bits=1n;
        for(let i=0;i<m;i++)if(p[i]===i){bits=(bits|(bits<<BigInt(s[i])))&cap;}
        if((bits>>BigInt(n))&1n)deleted.push(q);else for(let j=changes.length-1;j>=0;j--){const[b,a,z]=changes[j];p[b]=b;s[a]=z;}
      }
      let roots=[],dp=[1n];for(let i=0;i<m;i++)if(p[i]===i){roots.push(i);const bits=dp[dp.length-1];dp.push((bits|(bits<<BigInt(s[i])))&cap);}
      let remaining=n, red=new Set();
      for(let i=roots.length-1;i>=0;i--){if(((dp[i]>>BigInt(remaining))&1n)===0n){red.add(roots[i]);remaining-=s[roots[i]];}}
      if(remaining!==0)throw Error("balance");
      const colors=Array.from({length:m},(_,i)=>red.has(find(i))?0:1);
      const pal=labels.filter(q=>edges.get(q).some(e=>colors[Math.floor(e/m)]!==colors[e%m])).sort((a,b)=>a-b);
      if(pal.length!==labels.length-deleted.length)throw Error("nonmaximal");
      return {colors,pal,deleted:deleted.length};
    }
    const orders=[labels.slice().sort((a,b)=>a-b),labels.slice().sort((a,b)=>b-a),labels.slice().sort((a,b)=>edges.get(a).length-edges.get(b).length||a-b),labels.slice().sort((a,b)=>edges.get(b).length-edges.get(a).length||a-b)];
    let best=null;for(const o of orders){const x=greedy(o);if(!best||x.pal.length<best.pal.length)best=x;}
    // Independent arithmetic and enumeration: doubled Cartesian x=2a-b,y=b;
    // loop from A to B, no reliance on the uncolored label graph.
    const A=[],B=[];W.forEach(([a,b],i)=>(best.colors[i]===0?A:B).push([2*a-b,b]));
    let P2=new Set();for(const [x,y] of A)for(const[u,v]of B){const t=(x-u)**2+3*(y-v)**2;if(t%4)throw Error("integrality");P2.add(t/4);}
    if(A.length!==n||B.length!==n||JSON.stringify([...P2].sort((a,b)=>a-b))!==JSON.stringify(best.pal))throw Error("replay");
    return {n,ambientLabels:labels.length,K:best.pal.length,gcd:best.pal.reduce(gcd,0),colors:best.colors,palette:best.pal,edgeReplay:A.length*B.length};
  }
  let results=[];
  for(const P of [91,133,217,247,1729]){
    for(const [lower,upper,order] of [[0,1,0],[0.125,1.5,0],[0.25,2,0],[0.5,2.5,0],[0.25,2,1]]){
      const m=matching(P,lower,upper,order);
      if(!m){results.push({P,lower,upper,order,matched:false});continue;}
      let {W,root,root2}=m;
      for(const fraction of [1,0.5]){
        let V=W.slice();
        if(fraction!==1){let count=2*Math.floor(V.length*fraction/2);V.sort((x,y)=>norm(...x)-norm(...y)||x[0]-y[0]||x[1]-y[1]);V=V.slice(0,count);}
        const out=optimize(V),rad2=Math.max(...V.map(v=>norm(...v))),min2=Math.min(...V.map(v=>norm(...v)));
        results.push({P,lower,upper,order,fraction,matched:true,root,root2,rad2,min2,coordinates:V,...out});
      }
    }
  }
  return results;
};
console.log(JSON.stringify(experiment()));
