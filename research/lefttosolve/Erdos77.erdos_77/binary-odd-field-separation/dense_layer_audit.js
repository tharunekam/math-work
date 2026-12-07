function auditDenseLayerBounds(){
  function assert(v,w){if(!v)throw Error(w);}
  function parity(x){let v=0;while(x){x&=x-1;v^=1;}return v;}
  function pairs(a,b){return a.map(x=>b.map(y=>parity(x&y)));}
  function rank(m,p){
    if(!m.length)return 0;const a=m.map(row=>row.map(v=>(v%p+p)%p));let d=0;
    for(let j=0;j<a[0].length&&d<a.length;j++){
      let i=d;while(i<a.length&&!a[i][j])i++;if(i===a.length)continue;[a[d],a[i]]=[a[i],a[d]];
      const v=a[d][j];for(let r=d+1;r<a.length;r++){const c=a[r][j];if(c)for(let z=j;z<a[r].length;z++)a[r][z]=(a[r][z]*v-c*a[d][z]+p*p)%p;}d++;
    }return d;
  }
  function chooseSub(a,r){
    let num=1n,den=1n;for(let i=0;i<r;i++){num*=(1n<<BigInt(a-i))-1n;den*=(1n<<BigInt(r-i))-1n;}assert(num%den===0n,'Gaussian integer');return num/den;
  }
  // Four times the *continuous* deficiency maximum has integer value when
  // a,c,d are integers. This avoids using floating point even at half integers.
  function loss4(a,c,d){const j2=Math.max(0,Math.min(2*a,2*c,a+c-d));return j2*(2*(a+c-d)-j2);}
  function calc(d,a,c,color){
    let blue=0n,red=0n;
    for(let q=0;q<=Math.min(d,a);q++){
      let inj=1n;
      for(let i=0;i<q;i++)inj*=(1n<<BigInt(d))-(1n<<BigInt(i));
      const good=chooseSub(a,q)*inj;
      blue+=good*(1n<<BigInt((d-q)*c));
      // A nontrivial all-one target is compatible exactly when the left
      // coefficient kernel lies inside the hyperplane of even-weight vectors.
      const goodRed=a===0||c===0?good:(a-q<=a-1?chooseSub(a-1,a-q)*inj:0n);
      red+=goodRed*(1n<<BigInt((d-q)*c));
    }
    return color?red:blue;
  }
  const out={exact_affine_count_cases:0,exhaustive_label_assignments:0,partition_instances:0,partition_by_k:[],balanced_equality_checks:0,actual_layered_graphs:0,foreign_rank_checks:0,nonband_row_type_checks:0};
  for(let d=1;d<=10;d++)for(let a=1;a<=12;a++)for(let c=1;c<=12;c++){
    const n=2**d,expected=[calc(d,a,c,0),calc(d,a,c,1)],total=1n<<BigInt(d*(a+c));
    assert(expected[1]<=expected[0],'affine <= linear');
    // Bound C=4 suffices because ∏_{j>=1}(1−2^-j)>1/4.
    const extra4=loss4(a,c,d);const exponent4=4*a*c-extra4;
    const left=(expected[0]**4n)*(1n<<BigInt(exponent4));
    assert(left<=(4n*BigInt(Math.min(a,c)+1)*total)**4n,'Gaussian upper');
    out.exact_affine_count_cases++;
    if(d*(a+c)<=16){
      const counts=[0n,0n];
      for(let j=0;j<Number(total);j++){
        let z=j;const x=[],y=[];for(let k=0;k<a;k++){x.push(z%n);z=Math.floor(z/n);}for(let k=0;k<c;k++){y.push(z%n);z=Math.floor(z/n);}
        const all=pairs(x,y).flat();if(all.every(x=>!x))counts[0]++;if(all.every(x=>x===1))counts[1]++;
      }
      assert(counts[0]===expected[0]&&counts[1]===expected[1],'direct color counts');out.exhaustive_label_assignments+=Number(total);
    }
  }
  // Precompute the pair sum for each of the integer root window values and
  // incrementally accumulate it along the integer partition recursion.
  for(const k of [8,12,16,20,24,28,32,36,40,44,48]){
    const ds=[];for(let d=Math.ceil(2*k/5);d<=k/2;d++)ds.push(d);
    const table=ds.map(d=>Array.from({length:k+1},(_,a)=>Array.from({length:k+1},(_,c)=>loss4(a,c,d))));
    let partitions=0;const top=ds.map(()=>0);
    function walk(rem,max,parts,cost){
      if(!rem){partitions++;for(let s=0;s<ds.length;s++){assert(cost[s]<=(k-ds[s])**2,'partition bound');top[s]=Math.max(top[s],cost[s]);}return;}
      for(let v=Math.min(max,rem);v>=1;v--){const next=cost.slice();for(let s=0;s<ds.length;s++)for(const h of parts)next[s]+=table[s][v][h];parts.push(v);walk(rem-v,v,parts,next);parts.pop();}
    }
    walk(k,k,[],ds.map(()=>0));
    for(let s=0;s<ds.length;s++){assert(top[s]===(k-ds[s])**2,'balanced equality');out.balanced_equality_checks++;}
    out.partition_instances+=partitions*ds.length;out.partition_by_k.push([k,partitions,ds.length]);
  }
  let seed=567463;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}
  function shuffle(t){const a=Array.from({length:t},(_,i)=>i+1);for(let i=0;i<t-1;i++){const j=i+rnd()%(t-i);[a[i],a[j]]=[a[j],a[i]];}return a;}
  for(let D=2;D<=4;D++)for(let b=2;b<=7;b++)for(let trial=0;trial<3;trial++){
    const t=2**D-1,d=Math.max(1,D-2),n=t*b,A=Array.from({length:n},()=>Array(n).fill(0)),nonband=Array.from({length:n},()=>Array(n).fill(0));
    for(let u=0;u<b;u++){
      for(let i=0;i<t;i++)for(let j=0;j<=i;j++)A[u*t+i][u*t+j]=A[u*t+j][u*t+i]=rnd()%7;
      for(let v=0;v<u;v++){
        const isBand=u===v+1;
        const X=isBand?shuffle(t):Array.from({length:t},()=>rnd()>>>32-d);
        const Y=isBand?shuffle(t):Array.from({length:t},()=>rnd()>>>32-d);
        const part=pairs(X,Y);
        if(!isBand){assert(new Set(part.map(row=>row.join(''))).size<=2**d,'row type');out.nonband_row_type_checks++;}
        for(let i=0;i<t;i++)for(let j=0;j<t;j++){
          const r=u*t+i,c=v*t+j;A[r][c]=A[c][r]=part[i][j];if(!isBand)nonband[r][c]=nonband[c][r]=part[i][j];
        }
      }
    }
    for(const p of [3,5,11]){
      const band=A.map((row,i)=>row.map((x,j)=>x-nonband[i][j])),pivot=band.slice(t).map(r=>r.slice(0,n-t));
      const noiseRank=rank(nonband,p);
      assert(rank(pivot,p)===(b-1)*t,'perturbed pivot');
      assert(noiseRank<=(b-1)*(b-2)*(2**d),'noise rank');
      assert(rank(A,p)+noiseRank>=(b-1)*t,'rank lower');
      out.foreign_rank_checks++;
    }
    out.actual_layered_graphs++;
  }return out;
}
console.log(JSON.stringify(auditDenseLayerBounds(),null,2));
