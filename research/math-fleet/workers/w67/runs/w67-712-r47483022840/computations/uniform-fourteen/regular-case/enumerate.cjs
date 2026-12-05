function cubicExceptionShapes(){
  const E=[],perms=[];for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)E.push([i,j]);
  const ways=[1];for(let i=1;i<15;i++)ways.push(3*ways[i-1]);
  function perm(a){if(a.length===6){perms.push(E.map(([i,j])=>{let b=a[i],c=a[j];if(b>c)[b,c]=[c,b];return ways[E.findIndex(([u,v])=>u===b&&v===c)];}));return;}
    for(let v=0;v<6;v++)if(!a.includes(v))perm([...a,v]);}perm([]);
  const degree=Array(6).fill(0),multip=Array(15).fill(0),seen=new Set(),rows=[],hist={};let labelled=0;
  function rec(k,m,id){
    if(k<15){const [i,j]=E[k];for(let t=0;t<=Math.min(2,3-degree[i],3-degree[j]);t++){
       multip[k]=t;degree[i]+=t;degree[j]+=t;rec(k+1,m+t,id+t*ways[k]);degree[i]-=t;degree[j]-=t;}return;}
    if(m<4)return;labelled++;if(seen.has(id))return;
    for(const p of perms){let x=0;for(let i=0;i<15;i++)x+=p[i]*multip[i];seen.add(x);}
    const triples=Array(6).fill(0),sources=[];let n=0;
    for(let i=0;i<15;i++)for(let h=0;h<multip[i];h++){const [a,b]=E[i];triples[a]|=1<<n;triples[b]|=1<<n++;
    sources.push([a,b]);}
    for(let i=0;i<6;i++)for(let j=degree[i];j<3;j++){triples[i]|=1<<n++;sources.push([i]);}
    if(n>14)throw Error("support");
    let tau=7,minC=0;
    for(let mask=0;mask<1<<n;mask++){let k=0;for(let x=mask;x;x&=x-1)k++;if(k>tau)continue;
      if(!triples.every(t=>(t&mask)!==0))continue;if(k<tau){tau=k;minC=0;}minC++;}
    rows.push({id,m,used:n,triples,tau,minC});hist[tau]=(hist[tau]||0)+1;
  }
  rec(0,0,0);return {labelled,classes:rows.length,hist,rows};
}
if(require.main===module) console.log(JSON.stringify(cubicExceptionShapes()));
module.exports={cubicExceptionShapes};
