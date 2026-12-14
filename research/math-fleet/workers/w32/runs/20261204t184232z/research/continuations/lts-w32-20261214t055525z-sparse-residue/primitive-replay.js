// node primitive-replay.js residue-biclique.json > primitive-replay.json
function verify(data){
 const norm=(a,b)=>{let u=2n*a-b;return (u*u+3n*b*b)/4n};const d=(a,b)=>Number(norm(BigInt(a[0]-b[0]),BigInt(a[1]-b[1])));const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 let mixedEdges=0,primitiveRows=0,actualBlocksChecked=0,residueEntries=0;
 for(let row of data.results)for(let [kind,seed]of [["best",row.best],["primitive",row.primitive]]){
  if(!seed)continue;
  let W=[...seed.A,...seed.B],N=row.n;if(seed.A.length!==N||seed.B.length!==N||new Set(W.map(x=>x.join(","))).size!==2*N)throw Error("bad sizes or overlap");
  const P=BigInt(row.period);for(let s of [0,1]){
   const residues=new Set();
   for(let z of W){
    let sig=data.ambient[row.ci].period.map(p=>{let roots=[];for(let t=0;t<p;t++)if((t*t+t+1)%p===0)roots.push(t);if(roots.length!==2)throw Error("split roots");return ((z[0]+roots[s]*z[1])%p+p)%p}).join(",");
    residues.add(sig);residueEntries++;
   }
   if(residues.size!==W.length)throw Error("residue collision");
  }
  let S=new Set();for(let a of seed.A)for(let b of seed.B){let L=d(a,b);S.add(L);mixedEdges++;for(let block of row.blocks){if(!block.some(p=>L%p===0))throw Error("cover violation");actualBlocksChecked++}}
  let labels=[...S].sort((a,b)=>a-b);if(JSON.stringify(labels)!==JSON.stringify(seed.palette)||labels.length!==seed.K||labels.reduce(gcd,0)!==seed.gcd)throw Error("palette mismatch");
  if(kind==="primitive"){if(seed.gcd!==1)throw Error("not primitive");primitiveRows++}
 }
 let ambientPairChecks=0,checks=[],primitive=[];
 for(let config of data.ambient){
  let W=[],R=Math.ceil(Math.sqrt(4*config.r2/3));for(let y=-R;y<=R;y++)for(let x=-R;x<=R;x++)if(d([x,y],[0,0])>1&&d([x,y],[0,0])<=config.r2)W.push([x,y]);
  if(W.length!==config.N)throw Error("ambient mismatch");
  // match original ordering only to compare coordinates and counts; replay uses sets.
  W.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
  const N=W.length,L=new Int32Array(N*N),initial=Array.from({length:N},()=>new Set());let labels=new Set(),M=0;
  for(let i=0;i<N;i++)for(let j=0;j<i;j++){let l=d(W[i],W[j]);ambientPairChecks++;L[i*N+j]=L[j*N+i]=l;if(config.blocks.every(B=>B.some(p=>l%p===0))){initial[i].add(j);initial[j].add(i);labels.add(l);M++}}
  if(M!==config.actual_allowed_edges||JSON.stringify([...labels].sort((a,b)=>a-b))!==JSON.stringify(config.actual_allowed_labels))throw Error("ambient edges mismatch");
  function peel(n,mode){
   let H=initial.map(s=>new Set(s)),edges=M,rounds=0,supportCuts=0,gcdCuts=0,degreeCuts=0;
   while(edges){
    let remove=[];
    for(let i=0;i<N;i++)for(let j of H[i])if(i<j&&(H[i].size<n||H[j].size<n))remove.push([i,j]);
    if(remove.length)degreeCuts+=remove.length;
    else if(mode!=="degree"){
     // Build codegree via pairwise intersection of neighbor bitsets represented by word arrays.
     let C=new Uint16Array(N*N);
     for(let s of H){const v=Array.from(s);for(let i=0;i<v.length;i++)for(let j=i+1;j<v.length;j++){C[v[i]*N+v[j]]++;C[v[j]*N+v[i]]++}}
     for(let i=0;i<N;i++)for(let j of H[i])if(i<j){
      let A=[i],B=[j];
      for(let u of H[j])if(u!==i&&C[i*N+u]>=n)A.push(u);
      for(let v of H[i])if(v!==j&&C[j*N+v]>=n)B.push(v);
      if(A.length<n||B.length<n){remove.push([i,j]);supportCuts++;continue}
      if(mode==="primitive"){
       let g=L[i*N+j];outer:for(let u of A)for(let v of B)if(H[u].has(v)){g=gcd(g,L[u*N+v]);if(g===1)break outer}
       if(g!==1){remove.push([i,j]);gcdCuts++}
      }
     }
    }
    if(!remove.length)break;
    for(let [i,j]of remove){if(!H[i].delete(j)||!H[j].delete(i))throw Error("double deletion")}
    rounds++;edges-=remove.length;
   }
   return {edges,rounds,supportCuts,gcdCuts,degreeCuts};
  }
  for(let scope of data.scopes.filter(s=>s.ci===config.ci&&s.degreeEdges>0&&s.advancedEdges===0)){
   let result=peel(scope.n,"support");if(result.edges!==0)throw Error("support replay failed");checks.push({ci:config.ci,n:scope.n,...result});
  }
  for(let scope of data.scopes.filter(s=>s.ci===config.ci&&s.advancedEdges>0&&(config.blocks.length>1||s.n>=8))){
   let result=peel(scope.n,"primitive");let old=data.results.find(x=>x.ci===config.ci&&x.n===scope.n);if(old?.primitive&&result.edges===0)throw Error("primitive witness contradicted");primitive.push({ci:config.ci,n:scope.n,oldEdges:scope.advancedEdges,knownPrimitive:!!old?.primitive,...result});
  }
 }
 return {mixedEdges,primitiveRows,actualBlocksChecked,residueEntries,ambientPairChecks,extraRejectionReplays:checks,primitiveScopes:primitive};
}
console.log(JSON.stringify(verify(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
