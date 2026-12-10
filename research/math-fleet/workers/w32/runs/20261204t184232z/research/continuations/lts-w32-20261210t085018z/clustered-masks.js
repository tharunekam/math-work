function clustered(data) {
 const add=([a,b],[c,d])=>[a+c,b+d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],sq=([x,y])=>x*x+y*y;
 const gp=p=>{for(let a=1;a*a<p;a++){let b=Math.floor(Math.sqrt(p-a*a));if(a*a+b*b===p)return[BigInt(a),BigInt(b)]}throw Error("prime")};
 const prod=xs=>xs.reduce(mul,[1n,0n]),gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 let rng=0x74c53b19;function rand(){rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return(rng>>>0)/4294967296}
 const key=t=>t.join(","),out=[];
 for(const r of data.filter(x=>!x.code)){
  const ps=r.blocks.flat(),gs=ps.map(gp),q=ps.reduce((a,p)=>a*BigInt(p),1n),coef=r.coefficients.map(z=>z.map(BigInt));
  const hs=gs.map((_,i)=>mul(prod(gs.filter((_,j)=>i!==j)),coef[i]));
  let full=[{t:[],z:[0n,0n]}],off=0;
  for(const b of r.blocks){let h=hs.slice(off,off+b.length);off+=b.length;full=full.flatMap(a=>h.map((z,j)=>({t:[...a.t,j],z:add(a.z,z)})))}
  const X=BigInt(r.optimized.X),n=r.optimized.n;
  let pool=full.filter(a=>sq(a.z)<=X).map((a,i)=>({...a,i,cl:a.t.at(-1)%4})),lookup=new Map(pool.map(a=>[key(a.t),a.i])),m=pool.length;
  const baseline=r.optimized.points.map(a=>lookup.get(key(a.t))),frozen=baseline.find(i=>sq(pool[i].z)===X);
  if(baseline.some(i=>i===undefined)||frozen===undefined)throw Error("pool");
  let labels=new Map(),matrix=Array.from({length:m},()=>new Int32Array(m)),values=[];
  for(let i=0;i<m;i++)for(let j=i;j<m;j++){let l=sq(add(pool[i].z,pool[j].z)).toString();if(!labels.has(l)){labels.set(l,values.length);values.push(BigInt(l))}matrix[i][j]=matrix[j][i]=labels.get(l)}
  function measure(S){let seen=new Set();for(let a=0;a<S.length;a++)for(let b=a;b<S.length;b++)seen.add(matrix[S[a]][S[b]]);return seen}
  const base=measure(baseline);if(base.size!==r.optimized.K)throw Error("baseline");
  const projected=S=>r.blocks.every((b,j)=>new Set(S.map(i=>pool[i].t[j])).size===b.length);
  const valid=S=>{if(!projected(S)||new Set(S).size!==n||!S.includes(frozen))return false;let g=0n;for(const v of measure(S)){g=gcd(g,values[v]);if(g===1n)break}return g===1n};
  const classes=Array.from({length:4},(_,c)=>pool.filter(a=>a.cl===c).map(a=>a.i));
  let best=baseline.slice(),bestK=base.size,templates=0,validTemplates=0,templateImprovements=0,swaps=0,accepted=0;
  for(let it=0;it<1200;it++){
   let weights=r.blocks.map(b=>b.map(()=>rand())),pair=r.blocks.slice(1).map((b,j)=>r.blocks[j].map(()=>b.map(()=>rand()))),mode=it%3;
   let scores=pool.map(a=>a.t.reduce((s,t,j)=>s+weights[j][t]+(j?mode*pair[j-1][a.t[j-1]][t]:0),0)+0.08*rand());
   let S=[frozen];
   for(let c=0;c<4;c++){let opts=classes[c].filter(i=>i!==frozen).sort((a,b)=>scores[a]-scores[b]);S.push(...opts.slice(0,r.quotas[c]-(pool[frozen].cl===c?1:0)))}
   templates++;if(S.length!==n||!projected(S))continue;validTemplates++;let K=measure(S).size;
   if(K<bestK&&valid(S)){best=S;bestK=K;templateImprovements++}
  }
  // Simultaneous two- to eight-point replacements in one coordinate slice, preserving quotas.
  let S=best.slice(),counts=new Int32Array(values.length),used=new Set(S),K=0;
  function inc(l,d){let old=counts[l];counts[l]+=d;if(counts[l]<0)throw Error("count");if(old===0&&d>0)K++;if(counts[l]===0&&old>0)K--}
  for(let i=0;i<n;i++)for(let j=i;j<n;j++)inc(matrix[S[i]][S[j]],1);
  function replace(indices,news){
    let old=indices.map(i=>S[i]),before=K,idx=new Set(indices);
    function delta(sign){for(let i=0;i<n;i++)for(let j=i;j<n;j++)if(idx.has(i)||idx.has(j))inc(matrix[S[i]][S[j]],sign)}
    delta(-1);indices.forEach((i,j)=>S[i]=news[j]);delta(1);
    if(K<before&&valid(S)){old.forEach(i=>used.delete(i));news.forEach(i=>used.add(i));accepted++;return}
    delta(-1);indices.forEach((i,j)=>S[i]=old[j]);delta(1);if(K!==before)throw Error("rollback")
  }
  for(let it=0;it<10000;it++){
    let i=Math.floor(rand()*n);if(S[i]===frozen)continue;
    let a=pool[S[i]],j=Math.floor(rand()*r.blocks.length),v=Math.floor(rand()*r.blocks[j].length);
    let indices=[],news=[];
    if(it%4===0){let c=classes[a.cl],z=c[Math.floor(rand()*c.length)];if(!used.has(z)){indices=[i];news=[z]}}
    else if(v!==a.t[j]){
      let candidates=[];for(let k=0;k<n;k++){let x=pool[S[k]];if(S[k]===frozen||x.t[j]!==a.t[j])continue;
        let t=x.t.slice();t[j]=v;let z=lookup.get(key(t));if(z!==undefined&&!used.has(z)&&pool[z].cl===x.cl)candidates.push([k,z])}
      candidates.sort((a,b)=>a[0]-b[0]);let lim=1+Math.floor(rand()*8);for(let c of candidates)if(indices.length<lim&&(rand()<0.55||c[0]===i)){indices.push(c[0]);news.push(c[1])}
    }
    if(!indices.length)continue;swaps++;replace(indices,news)
  }
  if(!valid(S)||measure(S).size!==K||K>base.size)throw Error("final");
  out.push({n,blocks:r.blocks,targets:r.targets,quotas:r.quotas,q:q.toString(),X:X.toString(),previous:base.size,templateBest:bestK,final:K,templates,validTemplates,templateImprovements,swaps,accepted,points:S.map(i=>({t:pool[i].t,z:pool[i].z.map(String)}))});
 }
 return out
}
const fs=require('fs');
console.log(JSON.stringify(clustered(JSON.parse(fs.readFileSync(process.argv[2], 'utf8'))),null,2));
