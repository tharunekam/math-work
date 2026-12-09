function audit() {
  const V=Array.from({length:81},(_,i)=>Array.from({length:4},(_,j)=>Math.floor(i/3**j)%3));
  const encode=x=>x.reduce((n,a,j)=>n+a*3**j,0);
  const mod=x=>(x%3+3)%3;
  const third=(x,y)=>encode(V[x].map((a,j)=>mod(-a-V[y][j])));
  const q=x=>{const [a,b,c,d]=V[x];return mod(2*a*b+a*c+a*d+b*c+b*d+c*d)};
  const Q=V.map((_,i)=>q(i));
  const reps=V.map((_,i)=>i).filter(i=>i&&V[i].find(x=>x)===1);
  const O=reps.filter(i=>Q[i]===0);
  const dot=(x,y)=>mod(V[x].reduce((n,a,j)=>n+a*V[y][j],0));
  const tangent=O.map(s=>{const a=reps.filter(n=>dot(n,s)===0&&O.filter(t=>dot(n,t)===0).length===1);if(a.length!==1)throw Error('tangent');return a[0]});
  if(O.length!==10)throw Error('ovoid');
  const bins=V.map((_,i)=>tangent.map((t,j)=>3*j+dot(t,i)));
  const dif=(x,y)=>encode(V[x].map((a,j)=>mod(a-V[y][j])));
  const adj=V.map((_,i)=>V.map((_,j)=>!!Q[dif(i,j)]));
  const cnt=Array(14).fill(0), viable=Array(14).fill(0), maxT=Array(14).fill(-1), score=Array(14).fill(-100);
  const support=Array(10).fill(0), b=Array(30).fill(0), supportCounts=Array(10).fill(0);
  function scoreWeight(k,i,M,high) {
    if(2*(M+k-i)+k>29)return;
    if(i===k){
      let T=0;for(let j=0;j<30;j+=3)T+=Math.min(b[j],b[j+1],b[j+2]);
      cnt[M]++;maxT[M]=Math.max(maxT[M],T);
      const h=11-3*M+T;
      if(h>=1){viable[M]++;score[M]=Math.max(score[M],2*(h-2)+3*(M-6));}
      return;
    }
    for(let w=1;w<=3;w++){
      if(i&&w+high>4)continue;
      for(const j of bins[support[i]])b[j]+=w;
      scoreWeight(k,i+1,M+w,Math.max(w,high));
      for(const j of bins[support[i]])b[j]-=w;
    }
  }
  function extend(k,candidates){
    supportCounts[k]++; scoreWeight(k,0,0,0);
    if(k===9)return;
    for(let i=0;i<candidates.length;i++){
      const x=candidates[i], forbidden=new Set();
      for(let j=0;j<k;j++)forbidden.add(third(x,support[j]));
      support[k]=x;
      extend(k+1,candidates.slice(i+1).filter(y=>adj[x][y]&&!forbidden.has(y)));
    }
  }
  supportCounts[0]=1;scoreWeight(0,0,0,0);
  support[0]=0;extend(1,V.map((_,i)=>i).filter(i=>adj[0][i]));
  return {O,supportCounts,cnt,maxT,viable,score};
}
console.log(JSON.stringify(audit()));
