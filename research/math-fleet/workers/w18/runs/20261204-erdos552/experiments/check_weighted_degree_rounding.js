"use strict";
function runChecks(){
  const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
  const sum=a=>a.reduce((s,x)=>s+x,0);
  const sq=x=>x*x;
  const counts={labeled_graphs:0,c4free_graphs:0,weighted_threshold_checks:0,below_square_rounding_checks:0,degree_class_checks:0,arithmetic_tradeoff_checks:0};
  function check(adj,strict=false){
    const n=adj.length,d=adj.map(a=>a.length),min=Math.min(...d),max=Math.max(...d);
    const seen=new Uint8Array(n*n);
    let pairs=0;
    for(let v=0;v<n;v++){
      const a=adj[v];
      for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++){
        const u=Math.min(a[i],a[j]),w=Math.max(a[i],a[j]),key=u*n+w;
        if(seen[key]){if(strict)throw Error("C4 in constructed graph");return null}
        seen[key]=1;pairs++;
      }
    }
    const rho=Array(n).fill(n-1);
    for(let u=0;u<n;u++)for(let w=u+1;w<n;w++)if(seen[u*n+w]){rho[u]--;rho[w]--;}
    const K=Math.max(...d.map((v,i)=>v-1+rho[i]));
    for(let i=0;i<n;i++)assert(rho[i]===n-1-sum(adj[i].map(u=>d[u]-1)),"local defect identity");
    if(min>=2)assert(K<=n-2-min*(min-2),"refined K");
    const total=sum(d);
    for(let b=1;b<=max;b++){
      const S=total-b*n,positive=d.filter(g=>g>b);
      if(S<0||!positive.length)continue;
      const L=Math.max(0,b-min),f=d.map(g=>g-b),x=f.map(k=>n*k-S),y=adj.map(a=>sum(a.map(u=>x[u])));
      const norm=sum(x.map(sq)),image=sum(y.map(sq));
      assert(Number.isSafeInteger(norm*K)&&Number.isSafeInteger(image),"integer precision");
      assert(sum(x)===0&&image<=K*norm,"centered norm");
      let lower=0,weight=0;
      for(let i=0;i<n;i++)if(f[i]>0){
        const gap=d[i]*(n*(b-1)+S)-n*(n-1);
        if(gap>0){assert(y[i]<=-gap,"local signed upper");lower+=sq(gap)}
        weight+=f[i]*(f[i]+L);
      }
      assert(lower<=image&&norm<=n*n*weight&&lower<=K*n*n*weight,"weighted inequality");
      counts.weighted_threshold_checks++;
      if(n<=b*b&&(b-1)*(b-1)>4*K*(1+L)){
        assert(sq(n*(b*b-n)+(b+1)*S)<=K*(1+L)*n*n,"integer rounding");
        counts.below_square_rounding_checks++;
      }
    }
    const q=Math.round(Math.sqrt(n+1));
    if(q>=5&&n===q*q-1&&min>=q-1&&total>=q*n){
      const S=total-q*n,X=d.map((v,i)=>v===q+2?i:-1).filter(i=>i>=0),t=X.length,l=d.filter(v=>v===q-1).length;
      assert(max<=q+2,"degree band");
      assert(t<=q,"maximum degree exceptional count");
      if(t){
        const I=sum(X.map(i=>adj[i].filter(j=>d[j]===q-1).length));
        assert(I>=q*t&&l*(q+t-1)>=q*q*t,"exceptional incidence");
        assert(S<=n+t-2*l,"surplus bound");
      }
      counts.degree_class_checks++;
    }
    return {vertices:n,min_degree:min,max_degree:max,degree_sum:total,defect_weight_K:K,distinct_two_paths:pairs};
  }
  for(let n=2;n<=6;n++){
    const edges=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)edges.push([u,v]);
    for(let mask=0;mask<2**edges.length;mask++){
      counts.labeled_graphs++;
      const adj=Array.from({length:n},()=>[]);
      for(let i=0;i<edges.length;i++)if(mask&(1<<i)){const [u,v]=edges[i];adj[u].push(v);adj[v].push(u)}
      if(check(adj))counts.c4free_graphs++;
    }
  }
  // Exact independent scan of the real-incidence necessary inequality for every
  // possible high-class size within the first-stage upper bound.
  for(let q=5;q<=1024;q++){
    const N=q*q-1;
    for(let t=1;t<=2*(q-1);t++){
      const lmin=Math.ceil(q*q*t/(q+t-1));
      const lmax=Math.min(Math.floor(2*N/3),Math.floor((N+t)/2));
      if(lmin<=lmax){
        assert(t<=q+1,"quadratic exclusion");
        if(t===q+1){
          assert(lmin===lmax&&2*lmin===q*(q+1),"equality case");
          assert(Math.ceil((q+1)*(q+1)*t/(q+t))>lmax,"equality exclusion");
        }
      }
      counts.arithmetic_tradeoff_checks++;
    }
  }
  const cases=[];
  function binary(q,mod,s){
    const mul=(a,b)=>{let c=0;while(b){if(b&1)c^=a;b>>=1;a<<=1;if(a&q)a^=mod}return c};
    const M=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>mul(a,b)));
    const pow=(a,k)=>{let r=1;while(k){if(k&1)r=M[r][a];a=M[a][a];k>>=1}return r};
    const inv=Array.from({length:q},(_,a)=>a?pow(a,q-2):0);
    for(let a=1;a<q;a++)assert(M[a][inv[a]]===1,"field inverses");
    const dir=(x,y)=>x?M[y][inv[x]]:q;
    const V=[];for(let x=0;x<q;x++)for(let y=0;y<q;y++)if(x||y)V.push([x,y]);
    function graph(points,inf){
      const vv=points.map(([x,y])=>[1,x,y]).concat(inf.map(t=>t===q?[0,0,1]:[0,1,t]));
      const adj=Array.from({length:vv.length},()=>[]);
      for(let a=0;a<vv.length;a++)for(let b=a+1;b<vv.length;b++){
        const [x,y,z]=vv[a],[X,Y,Z]=vv[b];
        if((M[x][X]^M[y][Z]^M[z][Y])===0){adj[a].push(b);adj[b].push(a)}
      }
      return adj;
    }
    cases.push({kind:"binary_symplectic",q,...check(graph(V,[]),true)});
    if(s){
      const B=new Set(Array.from({length:q},(_,a)=>a).filter(a=>pow(a,s)===a));
      const subdirs=new Set(V.filter(([x,y])=>B.has(x)&&B.has(y)).map(([x,y])=>dir(x,y)));
      const inf=Array.from({length:q+1},(_,t)=>t).filter(t=>!subdirs.has(t)).slice(0,s*s-1);
      const points=V.filter(([x,y])=>!B.has(x)||!B.has(y));
      const result=check(graph(points,inf),true);
      assert(result.degree_sum-q*result.vertices===(s-2)*(s*s-1),"prior competitor");
      cases.push({kind:"binary_subfield",q,s,...result});
    }
  }
  binary(8,0b1011,2);binary(16,0b10011,0);binary(32,0b100101,0);binary(64,0b1000011,4);
  return {method:"Exact integer graph enumeration and independent incidence inequality scan",counts,cases,root_proved:false,lean_kernel_certificate:false};
}
console.log(JSON.stringify(runChecks(), null, 2));
