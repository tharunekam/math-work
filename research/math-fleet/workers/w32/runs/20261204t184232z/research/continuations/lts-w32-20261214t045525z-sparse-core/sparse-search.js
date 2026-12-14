// Node.js: node sparse-search.js path/to/annular-results.json
const fs=require('fs');
function experiment(old){
  function norm(a,b){return a*a-a*b+b*b}
  function dist(a,b){return norm(a[0]-b[0],a[1]-b[1])}
  function gcd(a,b){return b?gcd(b,a%b):Math.abs(a)}
  let seed=320173;
  function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
  function run(row,index,n){
    const W=row.coordinates.filter(z=>norm(...z)>1),N=W.length,h=N-2*n;
    const orig=row.coordinates.map((z,i)=>[z.join(","),row.colors[i]]);
    const initial=new Map(orig);
    const M=new Int32Array(N*N), edges=new Map();
    for(let i=0;i<N;i++)for(let j=0;j<i;j++){let l=dist(W[i],W[j]);M[i*N+j]=M[j*N+i]=l;if(!edges.has(l))edges.set(l,[]);edges.get(l).push(i,j)}
    const labels=[...edges.keys()], max=Math.max(...labels);
    function counts(c){const C=new Int32Array(max+1);for(let i=0;i<N;i++)if(c[i]===0)for(let j=0;j<N;j++)if(c[j]===1)C[M[i*N+j]]++;return C}
    function pal(C){return labels.filter(l=>C[l]>0).sort((a,b)=>a-b)}
    function trim(c,order){let out=new Int8Array(N).fill(2);for(let q=0;q<2;q++){let a=[...W.keys()].filter(i=>c[i]===q);a.sort(order);if(a.length<n)throw Error("insufficient trim");for(let i of a.slice(0,n))out[i]=q}return out}
    const radial=(i,j)=>norm(...W[i])-norm(...W[j])||i-j;
    const baseline=trim(W.map(z=>initial.get(z.join(","))),radial);
    let best=baseline, baseK=pal(counts(best)).length,bestK=baseK,greedyK=baseK;
    const orders=[(a,b)=>edges.get(a).length-edges.get(b).length||b-a,(a,b)=>b-a,(a,b)=>a-b,(a,b)=>edges.get(b).length-edges.get(a).length||b-a];
    const interval=((1n<<BigInt(h+1))-1n);
    let candidates=0;
    function root(P,i){while(P[i]!==i){i=P[i]}return i}
    function comps(P){let c=new Map();for(let i=0;i<N;i++){let k=root(P,i);if(!c.has(k))c.set(k,[]);c.get(k).push(i)}return [...c.values()]}
    function bits(C){let v=1n;for(let a of C)v|=v<<BigInt(a.length);return v}
    for(let order of orders){
      let P=Int32Array.from(W.keys()),sz=new Int32Array(N).fill(1);
      for(let l of [...labels].sort(order)){
        let q=P.slice(),s=sz.slice(),e=edges.get(l);
        for(let k=0;k<e.length;k+=2){let a=root(q,e[k]),b=root(q,e[k+1]);if(a===b)continue;if(s[a]<s[b])[a,b]=[b,a];q[b]=a;s[a]+=s[b]}
        const C=comps(q);
        if(((bits(C)>>BigInt(n))&interval)!==0n){P=q;sz=s}
      }
      let C=comps(P),v=bits(C),target=n;
      for(let s=n;s<=N-n;s++)if((v>>BigInt(s))&1n)if(Math.abs(s-N/2)<Math.abs(target-N/2)||!((v>>BigInt(target))&1n))target=s;
      const dp=[1n];for(let a of C)dp.push(dp.at(-1)|(dp.at(-1)<<BigInt(a.length)));
      let c=new Int8Array(N).fill(1);
      for(let i=C.length-1;i>=0;i--){if(!((dp[i]>>BigInt(target))&1n)){for(let j of C[i])c[j]=0;target-=C[i].length}}
      if(target!==0)throw Error("subset reconstruction");
      for(let f of [radial,(i,j)=>-radial(i,j),(i,j)=>i-j]){
        let d=trim(c,f),k=pal(counts(d)).length;candidates++;
        if(k<bestK){best=d;bestK=k}
      }
    }
    greedyK=bestK;
    let c=best.slice(),C=counts(c),accepted=0,improved=0, trials=N>500?6000:12000;
    for(let t=0;t<trials;t++){
      let i=rand(N),j=rand(N),x=c[i],y=c[j];if(i===j||x===y)continue;
      let D=new Map();function add(l,v){D.set(l,(D.get(l)||0)+v)}
      for(let k=0;k<N;k++)if(k!==i&&k!==j&&c[k]<2){
        let z=c[k],li=M[i*N+k],lj=M[j*N+k];
        if(x<2&&x!==z)add(li,-1);if(y<2&&y!==z)add(lj,-1);
        if(y<2&&y!==z)add(li,1);if(x<2&&x!==z)add(lj,1)
      }
      let change=0;for(let [l,d] of D){if(C[l]+d<0)throw Error("negative multiplicity");change+=Number(C[l]+d>0)-Number(C[l]>0)}
      if(change<=0){for(let [l,d] of D)C[l]+=d;c[i]=y;c[j]=x;accepted++;if(change<0){improved++;bestK+=change}}
    }
    let palette=pal(counts(c));if(palette.length!==bestK||JSON.stringify(palette)!==JSON.stringify(pal(C)))throw Error("incremental mismatch");
    const A=W.filter((z,i)=>c[i]===0),B=W.filter((z,i)=>c[i]===1);
    if(A.length!==n||B.length!==n)throw Error("bad cardinality");
    return {P:row.P,source_index:index,source_radius2:row.rad2,source_lower:row.lower,n,ambient:N,holes:h,baseline:baseK,greedy:greedyK,K:palette.length,gcd:palette.reduce(gcd,0),trials,accepted,improved,greedy_candidates:candidates,A,B,palette}
  }
  let results=[];
  for(let P of [91,133,217,247,1729]){
    let rows=old.map((r,i)=>({r,i})).filter(({r})=>r.P===P&&r.fraction===1);
    let compact=rows.filter(({r})=>r.lower===0).sort((x,y)=>x.r.K-y.r.K)[0],ann=rows.filter(({r})=>r.lower>0).sort((x,y)=>x.r.K-y.r.K)[0];
    for(let {r,i} of [compact,ann])for(let q of [4,8])results.push(run(r,i,Math.floor((P-1)/q)));
  }
  return results;
}
console.log(JSON.stringify(experiment(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
