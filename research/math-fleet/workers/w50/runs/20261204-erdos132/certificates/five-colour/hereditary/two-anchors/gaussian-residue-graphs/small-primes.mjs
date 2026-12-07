export function residueProfiles(p,all=false) {
 const mod=n=>(n%p+p)%p,N=p*p,k=(a,b)=>mod(a)*p+mod(b);
 const std=(a,b)=>mod(a)===0||mod(b)===0||mod(a-b)===0||mod(a+b)===0;
 const base=[[0,0],[1,0],[0,1],[p-1,0]],full=[],seen=new Set;
 for(let j=-1;j<p;j++){let U=j<0?[0,1]:[1,j];if(!all&&std(...U))continue;
  const allowed=(a,b)=>std(a,b)||std(U[0]*a+U[1]*b,U[1]*a-U[0]*b);
  const dirs=Array.from({length:p},(_,c)=>c).filter(c=>allowed(1,c)).join(',');if(!all&&seen.has(dirs))continue;seen.add(dirs);
  const can=new Uint8Array(N);for(let a=0;a<p;a++)for(let b=0;b<p;b++)
   if(base.every(([x,y])=>allowed(a-x,b-y)))can[k(a,b)]=1;
  let S=[0],used=new Set(S),E=0;
  const next=t=>[k(Math.floor(t/p)+1,t%p),k(Math.floor(t/p)-1,t%p),k(Math.floor(t/p),t%p+1),k(Math.floor(t/p),t%p-1)];
  for(let i=0;i<S.length;i++){let t=S[i];for(let v of next(t))if(can[v]){E++;if(!used.has(v)){used.add(v);S.push(v);}}}
  full.push({U,edges:E/2,count:S.length,S:S.map(t=>[Math.floor(t/p),t%p])});
 }return full;
}