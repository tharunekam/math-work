function replay(){
  const add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],norm=([a,b])=>a*a+b*b,scale=([a,b],k)=>[a*k,b*k],mod=(x,q)=>(x%q+q)%q;
  function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){[a,b]=[b,a%b]}return a}
  function inv(a,q){let b=q,u=1n,v=0n;while(b){const k=a/b;[a,b]=[b,a-k*b];[u,v]=[v,u-k*v]}if(a!==1n)throw Error("inverse");return mod(u,q)}
  function div(z,w){const t=mul(z,conj(w)),q=norm(w);if(t.some(x=>x%q!==0n))throw Error("division");return t.map(x=>x/q)}
  const prod=gs=>gs.reduce(mul,[1n,0n]),key=z=>z.join(","),unkey=s=>s.split(",").map(BigInt),check=(c,m)=>{if(!c)throw Error(m)};
  function gaussian(p){for(let a=1;a*a<=p;a++){let b=Math.floor(Math.sqrt(p-a*a));if(a*a+b*b===p)return [BigInt(a),BigInt(b)]}throw Error("prime representation")}
  function build(gs,hs,core){
    const g=gs.length,U=gs.map(()=>new Set()),W=[];
    for(let i=0;i<g;i++)for(let j=0;j<g;j++)if(i!==j){
      const gi=gs[i],gj=gs[j],Pi=norm(gi),Pj=norm(gj);
      for(const h of hs){
        // Compute physical rational-coordinate numerators, reducing each modulo Pi.
        const target=scale(conj(mul(gi,gj)),h);
        const z=scale(mul(conj(gj),target),inv(Pj,Pi));
        const center=mul(z,conj(gi)).map(x=>mod(x+Pi/2n,Pi)-Pi/2n);
        let u=div(center,conj(gi));if(mod(u[0]+u[1],2n))u=add(u,gi);
        const v=div(sub(mul(gj,u),target),gi);
        check(mod(v[0]+v[1],2n)===1n,"parity");
        U[i].add(key(u)); if(!core)U[i].add(key(add(u,scale(gi,2n))));
        U[j].add(key(sub(v,gj)));W.push({i,j,h,u,v});
      }
    }
    return {U,W};
  }
  const ctr={3:[[1,3,2],[0,1,2],[1,3,0]],4:[[1,3,2,0],[1,2,1,3],[0,1,3,2]],5:[[1,3,2,0,1],[2,1,3,0,1],[3,2,0,2,1]],6:[[1,3,2,0,1,2],[1,3,0,1,3,2],[0,2,1,3,0,2]]};
  const units=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]];
  function run(gs,hs,core){
    const {U,W}=build(gs,hs,core),g=gs.length,Ps=gs.map(norm),Q=Ps.reduce((a,b)=>a*b,1n),n=U.reduce((s,x)=>s+x.size,0);
    // Use the rational common coordinate representation, not the scaled Cartesian point sets.
    const A=U.map((S,i)=>[...S].map(s=>mul(unkey(s),conj(gs[i])))),B=A.map((S,i)=>S.map(([x,y])=>[x+Ps[i],y]));
    function label(a,b,i,j){
      const den=Ps[i]*Ps[j],num=norm(sub(scale(a,Ps[j]),scale(b,Ps[i]))),full=Q*num;
      check(full%(den*den)===0n,"integrality");return full/(den*den);
    }
    let all=new Set(),common=null,classes=new Set(),GCD=0n,radius=0n,integerLabels=0;
    const palettes=[];
    for(let i=0;i<g;i++){
      for(const a of [...A[i],...B[i]]){let r=Q*norm(a)/(Ps[i]*Ps[i]);if(r>radius)radius=r}
      palettes[i]=[];
      for(let j=0;j<g;j++){
        const S=new Set(); for(const a of A[i])for(const b of B[j]){const l=label(a,b,i,j);check(l>0n,"disjointness");S.add(l);all.add(l)}
        palettes[i][j]=S;
        if(i!==j)common=common===null?new Set(S):new Set([...common].filter(x=>S.has(x)));
      }
    }
    for(const l of all){GCD=gcd(GCD,l);const q=Q/gcd(Q,l);classes.add(q);if(q===1n)integerLabels++}
    check(GCD===1n&&radius<Q*Q,"normalization");
    const shifted=new Set();
    for(const {i,j,h,u,v} of W){
      const a=mul(u,conj(gs[i])),b=mul(v,conj(gs[j]));
      const l=label(a,b,i,j);check(l===Q*h*h&&palettes[i][j].has(l),"transport");
      // Reverse edge is present in the core as well, without an inserted translation.
      const aRev=sub(b,[Ps[j],0n]),bRev=add(a,[Ps[i],0n]);
      const rev=label(aRev,bRev,j,i);
      check(palettes[j][i].has(rev)&&Q/gcd(Q,rev)===Ps[i]*Ps[j],"reverse denominator");
      if(i<j)shifted.add(rev);
    }
    check(shifted.size===W.length/2&&(core?4:6)*shifted.size>=n,"linear bound");
    const controls=[];
    for(const code of [Array(g).fill(1),...ctr[g]]){
      const S=new Set();
      for(let i=0;i<g;i++)for(let j=0;j<g;j++)for(const a of A[i])for(const b of B[j]){
        const l=label(a,mul(units[code[j]],b),i,j);check(l>0n,"control disjointness");S.add(l)
      }
      controls.push(S.size)
    }
    return {gs:gs.map(z=>z.map(Number)),hs:hs.map(Number),n,quotas:U.map(s=>s.size),Q:String(Q),primitiveGcd:Number(GCD),rawRadiusSquared:String(radius),actualPalette:all.size,commonOffDiagonal:common.size,expectedCommon:hs.length,crossClassWitnesses:W.length,fullDenominatorWitnesses:shifted.size,denominatorClasses:classes.size,integerLabels,controls,edges:n*n};
  }
  const seeds=[];
  for(const ps of [[5,13,101],[5,13,101,109],[5,13,101,109,1009],[5,13,101,109,1009,1013],[17,29,1009,1013,10009]]){
    const gs=ps.map(gaussian),Q=gs.map(norm).reduce((a,b)=>a*b,1n);
    for(const hmax of [3,7,11]){const hs=[];for(let h=1;h<=hmax;h+=2)if(gcd(BigInt(h),Q)===1n)hs.push(BigInt(h));if(hs.length>=2)seeds.push([gs,hs])}
  }
  seeds.push([[[5,13],[17,29],[101,109],[1009,1013],[10009,10037]].map(ps=>prod(ps.map(gaussian))),[1n,3n,7n,9n,11n,19n]]);
  const enlarged=seeds.map(([g,h])=>run(g,h,false)),core=seeds.map(([g,h])=>run(g,h,true));
  return {enlarged,core,enlargedEdges:enlarged.reduce((s,r)=>s+r.edges,0),coreEdges:core.reduce((s,r)=>s+r.edges,0)};
}
console.log(JSON.stringify(replay(),null,2));
