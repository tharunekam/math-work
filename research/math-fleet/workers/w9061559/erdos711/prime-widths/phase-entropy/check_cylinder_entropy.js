function audit(){
  const c={syntheticFamilies:0,syntheticPairChecks:0,conditionalSteps:0,certificates:0,corruptionChecks:0,phaseVectors:0,cylinderChecks:0,supports:0,pairChecks:0,probabilityChecks:0,nontrivialProbabilityChecks:0,failures:0};
  const assert=(v,m)=>{if(!v)throw Error(m)};
  const pow=(x,n)=>BigInt(x)**BigInt(n);
  const choose=(n,r)=>{if(r<0||r>n)return 0n;let a=1n;for(let i=1;i<=r;i++)a=a*BigInt(n-i+1)/BigInt(i);return a};
  const fact=n=>{let a=1n;for(let i=2;i<=n;i++)a*=BigInt(i);return a};
  for(const k of [7,11,13]){
    const lines=[];for(let a=0;a<k;a++)for(let b=0;b<k;b++)lines.push(Array.from({length:k},(_,x)=>x*k+(a*x+b)%k));
    for(let x=0;x<k;x++)lines.push(Array.from({length:k},(_,y)=>x*k+y));
    for(const removed of [0,1,Math.floor(k/2)]){
      const rows=lines.slice(removed),g=rows.length,s=k*k,g0=k*(k-1)+2;
      assert(s<g&&g>=g0,"deficiency floor");c.syntheticFamilies++;
      for(let i=0;i<g;i++)for(let j=0;j<i;j++){assert(rows[i].filter(x=>rows[j].includes(x)).length<=1,"pair");c.syntheticPairChecks++}
      const state=Array(s).fill(-1),den=pow(k,k);
      function expected(){
        let total=0n;for(const v of state)total+=v===1?BigInt(k)*den:v===-1?6n*den:0n;
        for(const row of rows){let a=0,n=0;for(const x of row){a+=state[x]===1?1:0;n+=state[x]===-1?1:0}
          let p=0n;if(a===0){p=pow(k-6,n);if(n>0)p+=BigInt(6*n)*pow(k-6,n-1)}
          else if(a===1)p=pow(k-6,n);
          total+=24n*p*pow(k,k-n)
        }return total;
      }
      let curr=expected();assert(curr<12n*BigInt(g)*den,"initial cost");
      for(let x=0;x<s;x++){state[x]=0;let a=expected();state[x]=1;let b=expected();
        assert(BigInt(k-6)*a+6n*b===BigInt(k)*curr,"conditional expectation");
        if(a<=b){state[x]=0;curr=a}else curr=b;c.conditionalSteps++}
      const T=state.filter(v=>v===1).length;
      const hits=rows.filter(row=>row.filter(x=>state[x]===1).length>=2).length;
      assert(k*T+24*(g-hits)<12*g&&T<=Math.floor(12*g/k)&&2*hits>=g,"certificate");c.certificates++;
      for(let e=0;e<=Math.floor(g0/4);e++){const h=hits-e;assert(4*h>=g&&T<=Math.floor(48*h/k)&&h>=Math.ceil(g0/4),"corruption");c.corruptionChecks++}
    }
  }
  function* subsets(n,r,start=0,a=[]){if(!r){yield a;return}for(let i=start;i<=n-r;i++)yield* subsets(n,r-1,i+1,[...a,i])}
  for(const [P,ps,W] of [[6,[7,11],20],[8,[11,13],24],[10,[11,13,17,19],24]]){
    const vs=[];function rec(a){if(a.length===ps.length){if(a.reduce((s,x)=>s+x,0)%2===0)vs.push(a);return}for(let j=0;j<ps[a.length];j++)rec([...a,j])}rec([]);
    c.phaseVectors+=vs.length;const total=BigInt(vs.length);
    for(let h=1;h<=ps.length;h++)for(const J of subsets(ps.length,h)){
      const counts=new Map();for(const v of vs){const key=J.map(j=>v[j]).join(",");counts.set(key,(counts.get(key)||0)+1)}
      for(const count of counts.values()){assert(BigInt(count)*pow(P,h)<=total*pow(2,h),"cylinder");c.cylinderChecks++}
    }
    for(let t=2;t<=4;t++){
      const patterns=Array.from({length:ps.length+1},()=>new Set());
      for(const T of subsets(W,t)){
        const Cs=ps.map(p=>{let a=Array(p).fill(0);for(const x of T)a[x%p]++;return a.flatMap((v,i)=>v>=2?[i]:[])});
        assert(Cs.reduce((s,a)=>s+a.length,0)<=Number(choose(t,2)),"capacity");c.supports++;
        for(let i=0;i<t;i++)for(let j=0;j<i;j++){assert(ps.filter(p=>(T[i]-T[j])%p===0).length<=1,"prime pair");c.pairChecks++}
        for(let h=1;h<=ps.length;h++)for(const J of subsets(ps.length,h)){
          function add(a){if(a.length===h){patterns[h].add(J.map((j,i)=>j+":"+a[i]).join("|"));return}for(const v of Cs[J[a.length]])add([...a,v])}add([])
        }
      }
      for(let h=1;h<=ps.length;h++){
        const Js=[...subsets(ps.length,h)];let hits=0;
        for(const v of vs){if(Js.some(J=>patterns[h].has(J.map(j=>j+":"+v[j]).join("|"))))hits++}
        const num=choose(W,t)*pow(2n*choose(t,2),h),den=pow(P,h)*fact(h);
        assert(BigInt(hits)*den<=total*num,"probability");
        if(num<den)c.nontrivialProbabilityChecks++;
        c.probabilityChecks++;
      }
    }
  }
  return c;
}
console.log(JSON.stringify(audit(),null,2));
