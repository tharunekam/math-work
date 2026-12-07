// Exact arithmetic for transfer of weight between two vertices in the same part.
function replay() {
  const pos=x=>x>0n?x:0n;
  let seed=712;const rand=n=>{seed=(1664525*seed+1013904223)>>>0;return (seed>>>8)%n;};
  let cases=0,transfers=0,wallDirections=0,crossings=0;
  for(let k=0;k<512;k++){
    const n=2+rand(4),m=2+rand(4),N=n+m,T=BigInt(3+rand(14)),K=BigInt(rand(12));
    const p=Array.from({length:N},()=>BigInt(1+rand(9)));
    const arc=Array.from({length:N},()=>Array(N).fill(false));
    for(let a=0;a<n;a++)for(let b=n;b<N;b++)if(rand(2))arc[a][b]=true;else arc[b][a]=true;
    const faces=[];
    for(let a=0;a<N;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)if(rand(4)===0)faces.push([a,b,c]);
    const U=(q,v)=>q.reduce((s,w,z)=>s+(arc[v][z]?w:0n),0n);
    const score=q=>3n*q.reduce((s,w,z)=>s+w*pos(T-U(q,z))**2n,0n)+
      K*faces.reduce((s,f)=>s+f.reduce((t,z)=>t*q[z],1n),0n);
    const r=p.map((_,z)=>pos(T-U(p,z))),e=p.map((_,z)=>pos(U(p,z)-T));
    const grad=z=>3n*r[z]**2n-6n*p.reduce((s,w,v)=>s+(arc[v][z]?w*r[v]:0n),0n)+
      K*faces.reduce((s,f)=>s+(f.includes(z)?f.filter(a=>a!==z).reduce((t,a)=>t*p[a],1n):0n),0n);
    for(let i=0;i<N;i++)for(let j=0;j<N;j++)if((i<n)===(j<n)&&i!==j){
      const F=faces.reduce((s,f)=>s+(f.includes(i)&&f.includes(j)?p[f.find(a=>a!==i&&a!==j)]:0n),0n);
      const lo=p.map((_,z)=>arc[z][j]&&!arc[z][i]),hi=p.map((_,z)=>arc[z][i]&&!arc[z][j]);
      for(const tau of new Set([p[j],(p[j]+1n)/2n])){
        const q=p.slice();q[i]+=tau;q[j]-=tau;
        const energy=3n*p.reduce((s,w,z)=>s+w*(lo[z]?pos(tau-e[z])**2n:
          hi[z]?tau**2n-pos(tau-r[z])**2n:0n),0n);
        if(score(q)-score(p)!==tau*(grad(i)-grad(j))+energy-K*tau**2n*F)
          throw Error("finite signed transfer identity failed");
        transfers++;
        if(p.some((_,z)=>(lo[z]||hi[z])&&r[z]===0n&&e[z]===0n))wallDirections++;
        if(p.some((_,z)=>(lo[z]&&e[z]>0n&&e[z]<tau)||(hi[z]&&r[z]>0n&&r[z]<tau)))crossings++;
      }
    }cases++;
  }return {cases,transfers,wallDirections,crossings};
}
console.log(JSON.stringify(replay()));
