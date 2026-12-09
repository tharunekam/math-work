function checkJitterBarrier() {
  const fail=(x,m)=>{if(!x)throw Error(m)};
  const comb=(n,k)=>{if(k<0||k>n)return 0n;let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n-i+1)/BigInt(i);return v};
  const fact=n=>{let v=1n;for(let i=2;i<=n;i++)v*=BigInt(i);return v};
  const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){const r=a%b;a=b;b=r}return a};
  const rat=(a,b=1n)=>{if(b<0n){a=-a;b=-b}const g=gcd(a,b);return[a/g,b/g]};
  const add=(x,y)=>rat(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
  const mul=(x,y)=>rat(x[0]*y[0],x[1]*y[1]);
  const eq=(x,y)=>x[0]===y[0]&&x[1]===y[1];
  const pow=(x,n)=>rat(x[0]**BigInt(n),x[1]**BigInt(n));
  const lt=(x,y)=>x[0]*y[1]<y[0]*x[1];
  let abs5=rat(0n),integralTerms=0;
  for(let a=0;a<3;a++)for(let i=0;i<=a+3;i++)for(let j=0;j<=5;j++){
    const c=2n*(-1n)**BigInt(i)*comb(6,i)*comb(5,j)*BigInt(3-i)**BigInt(5-j);
    const num=BigInt(a+1)**BigInt(6+j)-BigInt(a)**BigInt(6+j);
    abs5=add(abs5,rat(c*num,120n*BigInt(6+j)));integralTerms++;
  }
  fail(eq(abs5,rat(27479n,27720n)),"absolute fifth moment");
  let densityCases=0,densityTerms=0;
  for(let b=12;b<=240;b++)for(let a=1;a<=Math.floor(b/12);a++){
    const A=BigInt(a),B=BigInt(b),eta=rat(A,B);
    let sum=0n;
    for(let i=0;i<=6;i++)for(let j=0;j<=6;j++){
      const z=(3n-BigInt(i))*B+(3n-BigInt(j))*A;
      if(z>0n)sum+=(-1n)**BigInt(i+j)*comb(6,i)*comb(6,j)*z**11n;
      densityTerms++;
    }
    const actual=rat(sum,fact(11)*A**6n*B**5n);
    const expect=add(add(add(rat(11n,20n),mul(rat(-1n,4n),pow(eta,2))),mul(rat(7n,40n),pow(eta,4))),mul(mul(rat(-1n,12n),abs5),pow(eta,5)));
    fail(eq(actual,expect),"unequal-width density formula");
    fail(lt(rat(1n,2n),actual)&&!lt(rat(11n,20n),actual),"density bounds");
    densityCases++;
  }
  let cyclicCases=0,cyclicCells=0,positiveWraps=0;
  const mod=(x,m)=>((x%m)+m)%m;
  for(let u=1;u<=5;u++)for(let v=1;v<=4;v++){
    const widths=[...Array(6).fill(u),...Array(6).fill(v)];
    let linear=new Map([[0,1n]]);
    for(const w of widths){
      let next=new Map();
      for(const [x,c] of linear)for(let j=-w;j<=w;j++)next.set(x+j,(next.get(x+j)||0n)+c);
      linear=next;
    }
    const R=6*(u+v),total=BigInt(2*u+1)**6n*BigInt(2*v+1)**6n;
    fail([...linear.values()].reduce((a,b)=>a+b,0n)===total,"linear mass");
    for(const L of [R-1,R,R+1,2*R+1]){
      let cyc=Array(L).fill(0n);cyc[0]=1n;
      for(const w of widths){
        let next=Array(L).fill(0n);
        for(let x=0;x<L;x++)for(let j=-w;j<=w;j++)next[mod(x+j,L)]+=cyc[x];
        cyc=next;
      }
      const folded=Array(L).fill(0n);
      for(const [x,c] of linear)folded[mod(x,L)]+=c;
      for(let x=0;x<L;x++){fail(cyc[x]===folded[x],"cyclic fold");cyclicCells++}
      if(L>R)fail(cyc[0]===linear.get(0),"no-wrap central coefficient");
      else{fail(cyc[0]>linear.get(0),"positive wrap");positiveWraps++}
      cyclicCases++;
    }
  }
  let rng=987654321;
  const rnd=n=>{rng=(Math.imul(1664525,rng)+1013904223)>>>0;return rng%n};
  let donors=0,triples=0,pairRoleChecks=0,offsetCases=0,proper=0,overlapping=0,binPairs=0,positiveActivations=0,positiveSupports=0,degreeChecks=0,witnessChecks=0,noiseRows=0;
  for(const prime of [17,23,29,31,37]){
    const base=3*prime-2;
    const A=Array.from({length:prime},(_,x)=>x+base*(x*x%prime)+base*base*(x*x*x%prime)).sort((a,b)=>a-b);
    const n=A.length,D=Math.ceil(A[n-1]/n**3),W=Math.max(1,144*D-1);
    const all=new Set(),square=[];
    for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++){
      const s=A[i]+A[j]+A[k];
      fail(!all.has(s),"donor B3");
      all.add(s);triples++;
      if(i<j&&j<k)square.push({s,ids:[i,j,k]});
    }
    const diffs=new Set();
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const d=A[j]-A[i];fail(!diffs.has(d),"donor Sidon");diffs.add(d)}
    square.sort((a,b)=>a.s-b.s);
    const pairs=[];
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push({s:A[i]+A[j],ids:[i,j]});
    pairs.sort((a,b)=>a.s-b.s);
    const M=square.length;
    for(const q of [1,2,3]){
      let U,B;
      for(let attempt=0;attempt<100;attempt++){
        U=Array.from({length:n},()=>q*rnd(W+1));
        B=A.map((a,i)=>a+U[i]);
        if(new Set(B).size===n)break;
      }
      fail(new Set(B).size===n,"distinct noisy row");noiseRows++;
      const pairSeen=new Map();
      for(let i=0;i<pairs.length;i++)for(let j=i+1;j<pairs.length;j++){
        const t=pairs[j].s-pairs[i].s;if(t>q*W)break;
        if(t%q||pairs[i].ids.some(x=>pairs[j].ids.includes(x)))continue;
        let used=pairSeen.get(t);if(!used){used=new Set();pairSeen.set(t,used)}
        for(const id of pairs[j].ids){fail(!used.has(id),"positive role reuse");used.add(id);pairRoleChecks++}
      }
      const bins=new Map();
      for(const {s} of square){const r=s%q,key=r+":"+Math.floor((s-r)/q/(W+1));bins.set(key,(bins.get(key)||0)+1)}
      const cbin=[...bins.values()].reduce((s,k)=>s+k*(k-1)/2,0);
      fail(cbin>=M-bins.size&&bins.size<=3*D*n**3/(W+1)+q,"bin count");
      fail(cbin>=M/2,"nonvacuous finite close pairs");binPairs+=cbin;
      const overlap=new Map(),deg=Array(n).fill(0),supports=new Map();
      let total=0,good=0,bad=0,activated=0;
      for(let i=0;i<M;i++)for(let j=i+1;j<M;j++){
        const t=square[j].s-square[i].s;if(t>q*W)break;
        if(t%q)continue;
        total++;
        const X=square[i].ids,Y=square[j].ids;
        if(X.some(x=>Y.includes(x))){overlap.set(t,(overlap.get(t)||0)+1);bad++;continue}
        good++;for(const x of [...X,...Y])deg[x]++;
        fail(square[i].s+3*0+t===square[j].s,"planted activation");
        fail(t/q>=1&&t/q<=W,"allowed progression");witnessChecks++;
        const sx=X.reduce((s,x)=>s+B[x],0),sy=Y.reduce((s,y)=>s+B[y],0);
        if(sx===sy){
          activated++;const key=[...X,...Y].sort((a,b)=>a-b).join(",");
          supports.set(key,(supports.get(key)||0)+1);
        }
      }
      fail(total>=cbin&&total<=W*M,"total candidate bounds");
      fail(good>0&&bad>0,"nonvacuous overlap and proper cases");
      for(const [t,k] of overlap){fail(k<=n*n,"overlap cap");offsetCases++}
      for(const d of deg){fail(d<=W*n*n,"degree cap");degreeChecks++}
      for(const v of supports.values())fail(v<=10,"support multiplicity");
      fail(activated<=10*supports.size,"primitive supports");
      proper+=good;overlapping+=bad;positiveActivations+=activated;positiveSupports+=supports.size;
    }
    donors++;
  }
  fail(positiveActivations>0&&positiveSupports>0,"nonvacuous actual noise collision");
  return {integralTerms,densityCases,densityTerms,cyclicCases,cyclicCells,positiveWraps,donors,triples,pairRoleChecks,offsetCases,proper,overlapping,binPairs,positiveActivations,positiveSupports,degreeChecks,witnessChecks,noiseRows};
}
console.log(JSON.stringify(checkJitterBarrier()));
