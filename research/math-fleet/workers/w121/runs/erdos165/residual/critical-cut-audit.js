// Run with Node.js. Exact finite audit, no external dependencies.
function audit(){
  const result={scope:"Exhaustive labelled triangle-free graphs through six vertices, including the empty graph. Finite exact tests only; not a proof of any asymptotic bound.",coefficients:[[1,8],[1,4],[1,3],[1,2],[2,3]],graphs:0,critical_instances:0,cut_matching_cover_checks:0,separator_checks:0,critical_separator_checks:0,finite_profile_checks:0,maximum_sets:0,active_closed_checks:0,critical_active_capacity_checks:0,active_outside_matching_checks:0};
  const check=(v,label)=>{if(!v)throw new Error(label)};
  const envelope=s=>s*(s+3)/2;
  for(let n=0;n<=6;n++){
    const size=1<<n,full=size-1,pc=Array(size).fill(0);
    for(let i=1;i<size;i++)pc[i]=pc[i>>1]+(i&1);
    const es=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)es.push([i,j]);
    for(let mask=0;mask<(1<<es.length);mask++){
      const nb=Array(n).fill(0);
      for(let e=0;e<es.length;e++)if(mask&(1<<e)){const [u,v]=es[e];nb[u]|=1<<v;nb[v]|=1<<u;}
      let triangle=false;
      for(const [u,v] of es)if((nb[u]&(1<<v))&&(nb[u]&nb[v])){triangle=true;break}
      if(triangle)continue;
      result.graphs++;
      const alpha=Array(size).fill(0),ind=[];
      for(let M=0;M<size;M++){
        if(M){const b=M&-M,v=31-Math.clz32(b);alpha[M]=Math.max(alpha[M^b],1+alpha[(M^b)&~nb[v]])}
        if(alpha[M]===pc[M])ind.push(M);
        check(pc[M]<=envelope(alpha[M]),"elementary triangle-free envelope");
      }
      const a=alpha[full];
      const critical=result.coefficients.filter(([p,d])=>alpha.every((s,M)=>d*(n-pc[M])>=p*(a*a-s*s)));
      result.critical_instances+=critical.length;
      const D=(p,s)=>p*(a*a-(a-s)*(a-s));
      const phi=(p,d,x)=>{let z=0;for(let s=0;s<=Math.floor(a/2);s++)if(d*x>=D(p,s)-d*envelope(s))z=Math.max(z,envelope(s));return z};
      const noCross=(L,R)=>{for(let m=L;m;m&=m-1){const v=31-Math.clz32(m&-m);if(nb[v]&R)return false}return true};
      const memo=new Map();
      const match=(L,R)=>{
        if(!L||!R)return 0;
        const key=L*size+R;
        if(memo.has(key))return memo.get(key);
        const b=L&-L,v=31-Math.clz32(b);
        let z=match(L^b,R);
        for(let m=nb[v]&R;m;m&=m-1)z=Math.max(z,1+match(L^b,R^(m&-m)));
        memo.set(key,z);return z;
      };
      for(let U=0;U<size;U++){
        const V=full^U,q=Math.min(pc[U],pc[V]),m=match(U,V);
        let cover=q;
        for(let X=0;X<size;X++){
          if(pc[X]<cover&&noCross(U&~X,V&~X))cover=pc[X];
          if(!noCross(U&~X,V&~X))continue;
          const A=U&~X,B=V&~X;
          const s=Math.min(alpha[A],alpha[B]),small=alpha[A]<=alpha[B]?A:B;
          result.separator_checks++;
          check(alpha[A]+alpha[B]<=a,"anticomplete rank sum");
          for(const [p,d] of critical){
            check(d*(pc[X]+pc[small])>=D(p,s),"exact critical boundary");
            check(d*pc[X]>=D(p,s)-d*envelope(s),"envelope boundary");
            result.critical_separator_checks++;
          }
        }
        check(m===cover,"maximum matching equals exhaustive cover");
        result.cut_matching_cover_checks++;
        for(const [p,d] of critical){check(q<=m+phi(p,d,m),"cut profile");result.finite_profile_checks++}
      }
      for(const S of ind)if(pc[S]===a){
        result.maximum_sets++;
        for(let r=0;r<a;r++){
          const active=Array(n).fill(0);
          for(const I of ind)if(pc[I]>=a-r){
            const edges=[];
            const walk=(X,Y)=>{
              if(!X){for(const [u,v] of edges){active[u]|=1<<v;active[v]|=1<<u;}return}
              const b=X&-X,v=31-Math.clz32(b);
              for(let m=nb[v]&Y;m;m&=m-1){const u=31-Math.clz32(m&-m);edges.push([u,v]);walk(X^b,Y^(m&-m));edges.pop()}
            };
            walk(I&~S,S&~I);
          }
          for(let C=0;C<size;C++){
            let closed=true;
            for(let m=C;m;m&=m-1)if(active[31-Math.clz32(m&-m)]&~C){closed=false;break}
            if(!closed)continue;
            const t=Math.min(pc[S&C],r+1);
            check(alpha[full^C]<=a-t,"active cut rank drop");
            result.active_closed_checks++;
            const L=C&~S,R=(full^C)&~S,q=Math.min(pc[L],pc[R]),m=match(L,R);
            for(const [p,d] of critical){
              check(d*pc[C]>=D(p,t),"active closed set order");
              result.critical_active_capacity_checks++;
              check(q<=m+phi(p,d,m+a),"outside-only active cut profile");
              result.active_outside_matching_checks++;
            }
          }
        }
      }
    }
  }
  return {...result,passed:true};
}
console.log(JSON.stringify(audit(), null, 2));
