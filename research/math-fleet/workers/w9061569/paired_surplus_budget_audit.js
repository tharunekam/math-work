function audit() {
  const out={graphs:0,irregular:0,fanCapacityChecks:0,equalDegreeCommutatorChecks:0,arcPairChecks:0,positiveReciprocalControls:0,distinctHubReciprocalControls:0,directedSupports:0,admissibleSupports:[],shiftChecks:0,passed:true};
  const assert=(v)=>{if(!v)throw Error("audit assertion failed")};
  const count=(n)=>{let k=0;while(n){n&=n-1;k++}return k};
  function graph(n,edges){
    const N=Array(n).fill(0), all=(1<<n)-1;
    for(const [i,j] of edges){N[i]|=1<<j;N[j]|=1<<i}
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(count(N[i]&N[j])>1)return;
    const deg=N.map(count), L=N.map((v,i)=>{let r=0;for(let j=0;j<n;j++)if(i!==j&&!(v&N[j]))r|=1<<j;return r});
    out.graphs++;if(new Set(deg).size>1)out.irregular++;
    for(let h=0;h<n;h++){
      const U=all&~((1<<h)|N[h]);
      let union=0,total=0;
      for(let x=0;x<n;x++)if(N[h]&(1<<x)){let block=N[x]&U;assert(!(union&block));union|=block;total+=count(block)}
      assert(total===count(union)&&total<=count(U));out.fanCapacityChecks++;
    }
    for(let x=0;x<n;x++)for(let y=x+1;y<n;y++)if(deg[x]===deg[y]){
      assert(count(N[x]&L[y])===count(L[x]&N[y]));out.equalDegreeCommutatorChecks++;
    }
    const arcs=[];
    for(let x=0;x<n;x++)if(deg[x]>=3&&deg[x]%2===1&&count(L[x])===2&&count(L[x]&N[x])===1){
      const h=Math.log2(L[x]&N[x]), j=Math.log2(L[x]&~N[x]);
      if(deg[h]!==deg[x]-1||deg[j]!==deg[x]-1)continue;
      for(let i=0;i<n;i++)if(i!==h&&i!==j&&deg[i]===deg[x]-1&&(N[x]&(1<<i)))arcs.push({x,h,i,j});
    }
    for(let a=0;a<arcs.length;a++)for(let b=a+1;b<arcs.length;b++){
      const A=arcs[a],B=arcs[b];
      if(A.x===B.x||deg[A.x]!==deg[B.x])continue;
      const H=(1<<A.h)|(1<<B.h), K=(1<<A.i)|(1<<A.j)|(1<<B.i)|(1<<B.j);
      if((H&K)||count(N[A.x]&H)!==1||count(N[B.x]&H)!==1||count(N[A.x]&K)!==1||count(N[B.x]&K)!==1)continue;
      assert((A.i===B.j)===(B.i===A.j));out.arcPairChecks++;
      if(A.i===B.j){out.positiveReciprocalControls++;if(A.h!==B.h)out.distinctHubReciprocalControls++}
    }
  }
  for(let n=1;n<=6;n++){
    const e=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)e.push([i,j]);
    for(let m=0;m<(1<<e.length);m++)graph(n,e.filter((_,i)=>m&(1<<i)));
  }
  graph(7,[[0,1],[0,4],[0,5],[1,2],[1,4],[2,6],[3,5],[3,6],[5,6]]);
  assert(out.positiveReciprocalControls>0);
  for(let n=0;n<=4;n++){
    const e=[];for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j)e.push([i,j]);
    let ok=0;
    for(let m=0;m<(1<<e.length);m++){
      out.directedSupports++;const s=e.filter((_,i)=>m&(1<<i));
      if(!Array.from({length:n},(_,i)=>s.some(a=>a[0]===i)).every(Boolean))continue;
      if(!s.every(a=>s.every(b=>(a[0]===b[1])===(b[0]===a[1]))))continue;
      ok++;assert(n%2===0);
      const f=Array.from({length:n},(_,i)=>s.find(a=>a[0]===i)[1]);
      assert(s.length===n&&s.every(([i,j])=>f[i]===j&&f[j]===i&&i!==j));
    }
    out.admissibleSupports.push({vertices:n,count:ok});
  }
  assert(JSON.stringify(out.admissibleSupports.map(x=>x.count))===JSON.stringify([1,0,1,0,3]));
  for(let t=4;t<=100;t+=2)for(let u=1;u<=t;u++)for(let a=0;a<=20;a++){
    const s=t*t+1-2*u, b=t-u,F=s-1-t-t*b,K=s-t*t-1+u*b;
    const Q=x=>t*(t+1)+t*u*u+(2*(x-1)-2*t*t-3*t)*u;
    assert(Q(s-a)===Q(s)-2*u*a);
    assert((b-u+1)*(F-a)+Q(s-a)-t*(K-a)+u*(t-2)===(b-u+1)*F+Q(s)-t*K+u*(t-2)-a);
    if(a%2===0)assert((s-a)%2!==0);
    out.shiftChecks++;
  }
  return out;
}
console.log(JSON.stringify(audit(), null, 2));
