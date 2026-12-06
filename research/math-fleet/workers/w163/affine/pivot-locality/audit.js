function audit(){
  const assert=(p,msg)=>{if(!p)throw Error(msg)};
  const pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
  const hi=x=>31-Math.clz32(x);
  const graph=(m,bits)=>{const g=Array.from({length:m},()=>Array(m).fill(0));let c=0;for(let i=1;i<m;i++)for(let j=0;j<i;j++)g[i][j]=g[j][i]=(bits>>c++)&1;return g};
  const coherent=(g,s)=>{for(let i=0;i<g.length;i++)if(s>>i&1){let c=-1;for(let j=i+1;j<g.length;j++)if(s>>j&1){if(c<0)c=g[i][j];else if(c!==g[i][j])return false}}return true};
  const best=(g,mask)=>{let best=0;for(let s=mask;;s=(s-1)&mask){if(pop(s)>pop(best)&&coherent(g,s))best=s;if(!s)break}return best};
  const pivot=(a,b,c)=>{const x=hi(a^b),y=hi(a^c),z=hi(b^c);return [Math.max(x,y,z),Math.min(x,y,z)]};
  const vertices=s=>{const a=[];for(let x=s;;x=(x-1)&s){a.push(x);if(!x)break}return a};
  let graphs=0,subsets=0,tetra=0,capChecks=0,witnessChecks=0,localityCases=0,localityLines=0,dependencyChecks=0;
  for(let m=1;m<=4;m++){
    const n=1<<m,M=1<<n;
    const quads=[];
    for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++)
      quads.push([(1<<a)|(1<<b)|(1<<c)|(1<<d),[pivot(a,b,c),pivot(a,b,d),pivot(a,c,d),pivot(b,c,d)]]);
    for(let bits=0;bits<(1<<(m*(m-1)/2));bits++){
      const g=graph(m,bits),s=best(g,n-1),d=pop(s),bad=new Uint8Array(M);graphs++;
      for(const [mask,ps] of quads){let z=0;for(const [i,j] of ps)z^=g[i][j];if(z)bad[mask]=1;tetra++}
      for(let i=0;i<n;i++)for(let x=0;x<M;x++)if(x>>i&1)bad[x]|=bad[x^(1<<i)];
      let cap=0;for(let x=0;x<M;x++){if(!bad[x])cap=Math.max(cap,pop(x));subsets++}
      assert(cap===1<<d,"exact cap");
      let w=0;for(const x of vertices(s))w|=1<<x;
      assert(!bad[w]&&pop(w)===cap,"cube witness");
      assert(cap>m,"focusing");capChecks++;witnessChecks++;
    }
  }
  let seed=163071;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
  for(let rep=0;rep<180;rep++){
    const m=3+rnd(6),D=1+rnd(3),mode=rep%2;
    const F=Array.from({length:m},()=>Array(m).fill(0)),g=graph(m,rnd(1<<Math.min(28,m*(m-1)/2))),deps=[];
    const tables=Array.from({length:m},()=>Array(m));
    const per=Array(m).fill(0);
    for(let i=0;i<m;i++){for(let a=0;a<D&&i>0;a++)per[i]|=1<<rnd(i)}
    for(let i=1;i<m;i++)for(let j=0;j<i;j++){
      let f=0;
      if(mode===0)for(let a=0;a<D;a++){let h=rnd(i);if(h!==j)f|=1<<h}
      else f=(per[i]|per[j])&~(1<<j);
      F[i][j]=f;
      for(let h=0;h<i;h++)if(f>>h&1)deps.push((1<<i)|(1<<j)|(1<<h));
      tables[i][j]=Array.from({length:1<<(2*pop(f))},(_,z)=>z===0?g[i][j]:rnd(2));
    }
    let S=0;
    for(let s=0;s<(1<<m);s++)if(pop(s)>pop(S)&&deps.every(e=>(e&s)!==e))S=s;
    if(mode===0)assert(27*D*pop(S)**2>=8*m,"pair locality estimate");
    // For shared lower-coordinate dependencies choose an independent set of their graph.
    if(mode===1){
      let I=0;for(let s=0;s<(1<<m);s++)if(pop(s)>pop(I)&&per.every((f,i)=>!(s>>i&1)||!(s&f)))I=s;
      assert((D+1)*pop(I)>=m,"shared dependency estimate");
      assert(deps.every(e=>(e&I)!==e),"shared implies pair independence");
      S=I;
    }
    const V=vertices(S);
    for(let ai=0;ai<V.length;ai++)for(let bi=ai+1;bi<V.length;bi++){
      let a=V[ai],b=V[bi];if(!a||!b)continue;
      let vals=[a,b,a^b].sort((x,y)=>hi(x)-hi(y));let low=vals[0],j=hi(low),i=hi(vals[1]),high=(vals[1]>>j&1)?vals[2]:vals[1];
      let code=0,pos=0;
      for(let h=0;h<i;h++)if(F[i][j]>>h&1){code|=((low>>h)&1)<<pos++;code|=((high>>h)&1)<<pos++}
      assert(code===0 && tables[i][j][code]===g[i][j],"restriction locality");
      localityLines++;
    }
    const C=best(g,S);assert((1<<pop(C))>pop(S),"restricted cube size");localityCases++;dependencyChecks+=deps.length;
  }
  return {graphs,subsets,tetra,capChecks,witnessChecks,localityCases,localityLines,dependencyChecks};
}
console.log(JSON.stringify(audit()));
