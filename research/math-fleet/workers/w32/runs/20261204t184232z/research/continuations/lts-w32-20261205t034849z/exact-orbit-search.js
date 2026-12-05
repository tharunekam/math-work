function exact(){
 const isPrime=p=>{if(p<2)return false;for(let q=2;q*q<=p;q++)if(p%q===0)return false;return true};
 const blocks=[[5,13],[29,61],[101,241],[401,997]].map(([a,b])=>Array.from({length:b-a+1},(_,i)=>a+i).filter(p=>p%4===1&&isPrime(p)));
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const out=[];
 for(const [R,d,m] of [[16,145,2],[24,145,2],[28,257,2],[8,29,1],[12,65,1]]){
  const P=[];for(let x=1;x<=2*R;x+=2)for(let y=1-2*R;y<=2*R;y+=2)if(x*x+y*y<=4*R*R)P.push([x,y]);
  const M=P.length,W=Array.from({length:4*R*R+1},(_,s)=>s?blocks.map(b=>b.reduce((v,p)=>s%p===0?v*p:v,1)):[0,0,0,0]);
  const ok=W.map((w,s)=>s>0&&w.reduce((a,b)=>a*b,1)>=d&&w.filter(v=>v>1).length>=m);
  const N=P.map(([x,y])=>P.map(([u,v],i)=>ok[((x-u)**2+(y-v)**2)/4]&&ok[((x+u)**2+(y+v)**2)/4]?i:-1).filter(i=>i>=0));
  const adj=N.map(a=>{let b=new Uint8Array(M);a.forEach(i=>b[i]=1);return b});
  let sizes=[],maxWitness=null;
  function enumerate(t,full){
   let nodes=0,count=0,best=null,bestMixed=null;
   function record(A,B){count++;let pts=I=>I.flatMap(i=>[P[i],P[i].map(v=>-v)]).map(z=>z.map(v=>(v+1)/2));let a=pts(A),b=pts(B),S=[...new Set(a.flatMap(([x,y])=>b.map(([u,v])=>(x-u)**2+(y-v)**2)))].sort((x,y)=>x-y);let necessary=blocks.map((_,j)=>S.some(s=>{let w=W[s].filter((_,i)=>i!==j);return w.reduce((a,b)=>a*b,1)<d||w.filter(v=>v>1).length<m})),z={A:a,B:b,S,n:2*t,k:S.length,gcd:S.reduce(gcd,0),necessary};if(!best||z.k<best.k)best=z;if(z.gcd===1&&necessary.filter(Boolean).length>=3&&(!bestMixed||z.k<bestMixed.k))bestMixed=z}
   function choose(A,C,B,start){if(B.length===t){record(A,B);return !full}for(let i=start;i<=C.length-(t-B.length);i++)if(choose(A,C,[...B,C[i]],i+1))return true;return false}
   function dfs(A,C,last){nodes++;if(A.length===t)return choose(A,C,[],0);let cnt=new Uint16Array(M);for(const b of C)for(const a of N[b])if(a>last)cnt[a]++;for(let a=last+1;a<M;a++)if(cnt[a]>=t){let D=C.filter(b=>adj[a][b]);if(dfs([...A,a],D,a))return true}return false}
   for(let a=0;a<M;a++)if(N[a].length>=t&&dfs([a],N[a],a))break;
   return {t,nodes,count,best,bestMixed};
  }
  for(let t=2;t<=12;t++){let q=enumerate(t,false);sizes.push({t,nodes:q.nodes,exists:q.count>0});if(!q.count){maxWitness=enumerate(t-1,true);break}}
  out.push({R,d,minBlocks:m,M,edges:N.reduce((s,a)=>s+a.length,0)/2,sizes,maxWitness});
 }
 return {blocks,out};
}
console.log(JSON.stringify(exact(),null,2));
