// Independent deterministic finite checks; floating logs are not a formal proof.
function verify(){
 const stats={laws:0,triples:0,conditionalChecks:0,generatedMassChecks:0,entropyChecks:0,diagonalChecks:0,peakChecks:0};
 const ln=Math.log, b=ln(2), tol=1e-9;
 const sum=a=>a.reduce((s,x)=>s+x,0), H=a=>-sum(a.map(v=>v>0?v*ln(v):0)), col=a=>sum(a.map(v=>v*v));
 const assert=(x,msg)=>{if(!x)throw Error(msg)};
 const near=(x,y,msg)=>assert(Math.abs(x-y)<tol*(1+Math.abs(x)+Math.abs(y)),msg+` ${x} ${y}`);
 const le=(x,y,msg)=>assert(x<=y+tol*(1+Math.abs(x)+Math.abs(y)),msg+` ${x} ${y}`);
 const shapes=[[2],[3],[2,2],[2,3],[3,3],[2,2,2],[2,3,4],[3,3,3],[2,2,2,2],[2,3,5],[4,5],[7,11]];
 let seed=77123;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 for(const dims of shapes){
  const k=dims.length,Q=dims.reduce((a,c)=>a*c,1),M=1<<k,full=M-1;
  const points=Array.from({length:Q},(_,n)=>dims.map((d,i)=>Math.floor(n/dims.slice(0,i).reduce((a,c)=>a*c,1))%d));
  const idx=v=>v.reduce((a,x,i)=>a+x*dims.slice(0,i).reduce((s,c)=>s*c,1),0);
  const proj=Array.from({length:M},(_,m)=>points.map(v=>idx(v.map((x,i)=>m>>i&1?x:0))));
  for(let mode=0;mode<8;mode++){
   let w=points.map((v,j)=>mode===0?1:mode===1?(j%3===0?4:0):mode===2?(sum(v)%2===0?1:0):mode===3?(j===0?40:1):mode===4?(v.every(x=>x===v[0])?5:0):mode===5?(j===0?1:0):mode===6?1+rand()%9:rand()%5);
   if(!sum(w))w[0]=1;const mass=sum(w),p=w.map(x=>x/mass),support=p.map((v,i)=>v>0?i:-1).filter(i=>i>=0);
   const marg=proj.map(pj=>{const a=Array(Q).fill(0);for(let x=0;x<Q;x++)a[pj[x]]+=p[x];return a});
   const ent=marg.map(H),S=sum(dims.map((_,i)=>ent[1<<i])),hp=H(p),f=sum(ent)/M,d=S-2*f,T=S-hp;
   const marginalCols=dims.map((_,i)=>col(marg[1<<i]));
   const peak=dims.map((_,i)=>Math.max(...marg[1<<i]));
   const K=Math.min(...peak.map(x=>Math.max(1,ln(1/x)-1)));
   let Csum=0,Isum=0;
   for(let i=0;i<k;i++){
    let ci=0,ii=0;
    const bi=1<<i;
    for(let m=0;m<M;m++)if(!(m&bi)){
     const joint=marg[m|bi],prev=marg[m],mi=ent[bi]-(ent[m|bi]-ent[m]);
     let c=0,avgKL=0,avgSq=0;
     for(let u=0;u<Q;u++)if(prev[u]>0){
      let q=Array(dims[i]).fill(0),base=q.map((_,a)=>marg[bi][idx(points[0].map((_,j)=>j===i?a:0))]);
      for(let a=0;a<dims[i];a++){let v=points[u].slice();v[i]=a;q[a]=joint[idx(v)]/prev[u];}
      const kl=sum(q.map((x,a)=>x>0?x*ln(x/base[a]):0));
      const sq=sum(q.map((x,a)=>(x-base[a])**2));
      le(Math.max(1,ln(1/peak[i])-1)*sq,kl,"KL to squared distance");
      avgKL+=prev[u]*kl;avgSq+=prev[u]*sq;c+=prev[u]*col(q);stats.conditionalChecks++;
     }
     near(mi,avgKL,"conditional mutual information");near(c-marginalCols[i],avgSq,"collision variance");
     ci+=c*2/M;ii+=mi*2/M;
    }
    Csum+=ci;Isum+=ii;
   }
   le(Isum,2*T-d,"conditional deficits");
   le(Csum,sum(marginalCols)+(2*T-d)/K,"ambiguity bound");
   let raw=Array(Q).fill(0),out=Array(Q).fill(0),zsum=0,amb=0,Dgen=0,maskEntropy=0;
   for(const x of support)for(const y of support)for(const z of support){
    const r=idx(points[x].map((a,i)=>(a+points[y][i]-points[z][i]+dims[i])%dims[i]));
    const num=w[x]*w[y]*w[z],prob=p[x]*p[y]*p[z];raw[r]+=num;
    let mult=0,post=[];
    for(let m=0;m<M;m++)if(proj[m][x]===proj[m][z]&&proj[full^m][y]===proj[full^m][z]){
      const likelihood=1/(M*marg[m][proj[m][z]]*marg[full^m][proj[full^m][z]]);
      mult+=likelihood;post.push(likelihood);
    }
    if(mult){let g=prob*mult;zsum+=g;out[r]+=g;Dgen+=g*ln(mult);maskEntropy+=g*H(post.map(v=>v/mult));let a=points[x].filter((v,i)=>v===points[y][i]&&v===points[z][i]).length;amb+=g*a;assert(post.length===2**a,"exact posterior mask support");}
    stats.triples++;
   }
   assert(sum(raw)===mass**3,"exact convolution mass");
   near(zsum,1,"generated mass");near(amb,Csum,"generated ambiguity");near(Dgen,2*f-k*b+maskEntropy,"relative entropy chain");le(maskEntropy,amb*b,"mask entropy bound");stats.generatedMassChecks+=4;
   for(let i=0;i<k;i++){
    const q=Array(Q).fill(0);for(let x=0;x<Q;x++)q[proj[1<<i][x]]+=out[x];
    for(let x=0;x<Q;x++)near(q[x],marg[1<<i][x],"output coordinate preserved");
   }
   const C=Q*Math.max(...raw)/mass**3, L=2*S-ln(Q)+ln(C);
   for(let x=0;x<Q;x++){assert(raw[x]>=w[x]*sum(w.map(v=>v*v)),"exact diagonal domination");stats.diagonalChecks++;}
   for(let i=0;i<k;i++){le(peak[i]**3,C/dims[i],"marginal atom bound");stats.peakChecks++;}
   le(ln(Q)-ln(C),hp-ln(col(p)),"diagonal entropy");le(T,L/2,"total correlation");le(ln(Q)-ln(C)-H(out),Dgen,"output information");le(H(out),S,"output subadditivity");le(d+(k-Csum)*b,L,"hidden mask inequality");le(d+(k-sum(marginalCols))*b/(1+b/K),L,"main inequality");stats.entropyChecks+=8;stats.laws++;
  }
 }
 return stats;
}
console.log(JSON.stringify(verify()));
