function checkLinkNormalization(){
  function assert(x,msg){if(!x)throw Error(msg)}
  const edge=(a,b)=>a<b?`${a},${b}`:`${b},${a}`;
  function pairs(n){let p=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)p.push([i,j]);return p}
  function tris(n,E){let T=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)if(E.has(edge(i,j))&&E.has(edge(i,k))&&E.has(edge(j,k)))T.push([i,j,k]);return T}
  function k4(n,E){for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++)if([a,b,c,d].every((v,i,A)=>A.slice(i+1).every(w=>E.has(edge(v,w)))))return true;return false}
  function forestRank(n,E){let p=Array.from({length:n},(_,i)=>i);function root(i){while(p[i]!==i)i=p[i];return i}let rank=0;for(let [a,b] of E){a=root(a);b=root(b);if(a!==b){p[b]=a;rank++}}return rank}
  function normalize(n,edges,faces){let E=new Set(edges.map(([a,b])=>edge(a,b))), N=Array.from({length:n},()=>new Map());for(let [a,b] of edges){N[a].set(b,b);N[b].set(a,a)}
    function root(x,y){let m=N[x];while(m.get(y)!==y)y=m.get(y);return y}
    function join(x,y,z){N[x].set(root(x,y),root(x,z))}
    for(let [a,b,c] of faces){join(a,b,c);join(b,a,c);join(c,a,b)}
    let ids=new Map(),origin=[];function id(x,y){let k=`${x},${root(x,y)}`;if(!ids.has(k)){ids.set(k,ids.size);origin.push(x)}return ids.get(k)}
    let NE=edges.map(([a,b])=>[id(a,b),id(b,a)]);let NT=faces.map(([a,b,c])=>[id(a,b),id(b,a),id(c,a)]);let ns=ids.size;
    assert(new Set(NE.map(([a,b])=>edge(a,b))).size===edges.length,"edge bijection");
    let nes=new Set(NE.map(([a,b])=>edge(a,b)));for(let t of NT)assert(t.every((v,i)=>nes.has(edge(v,t[(i+1)%3]))),"selected triangle exists");
    for(let x=0;x<ns;x++){let neighbors=NE.filter(e=>e.includes(x)).map(e=>e[0]===x?e[1]:e[0]);let es=NT.filter(t=>t.includes(x)).map(t=>t.filter(v=>v!==x));let ix=new Map(neighbors.map((v,i)=>[v,i]));assert(forestRank(neighbors.length,es.map(([a,b])=>[ix.get(a),ix.get(b)]))===neighbors.length-1,"selected link connected")}
    return {ns,NE,NT,nes,origin}
  }
  function rank2(edges,faces){let idx=new Map(edges.map(([a,b],i)=>[edge(a,b),i])),basis=new Map();for(let t of faces){let z=0n;for(let i=0;i<3;i++)z^=1n<<BigInt(idx.get(edge(t[i],t[(i+1)%3])));while(z){let k=z.toString(2).length-1;if(basis.has(k))z^=basis.get(k);else{basis.set(k,z);break}}}return basis.size}
  let p=pairs(6),stats={graphs:0,full_triangle_bijections:0,selected_families:0,strict_graphic_rank_improvements:0,strict_positive_improvements:0,example_checks:0,failures:0};
  let seed=0x868595;function rand(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed}
  for(let mask=0;mask<1<<p.length;mask++){
    let E=p.filter((_,i)=>mask>>i&1),es=new Set(E.map(([a,b])=>edge(a,b)));if(k4(6,es))continue;stats.graphs++;let T=tris(6,es),N=normalize(6,E,T);let all=tris(N.ns,N.nes);
    assert(all.length===T.length,"full triangle count");assert(new Set(all.map(t=>t.map(v=>N.origin[v]).sort((a,b)=>a-b).join(","))).size===T.length,"full triangle bijection");assert(!k4(N.ns,N.nes),"preserve K4-free");stats.full_triangle_bijections++;
    let B=T.filter(()=>rand()&0x10000);if(!B.length)continue;
    let BEs=new Set(B.flatMap(t=>t.map((v,i)=>edge(v,t[(i+1)%3])))),BE=E.filter(([a,b])=>BEs.has(edge(a,b))),M=normalize(6,BE,B);
    let old=forestRank(6,BE),newr=forestRank(M.ns,M.NE);assert(newr>=old,"graphic rank dominates");
    let rank=rank2(BE,B);assert(rank===rank2(M.NE,M.NT),"top kernel preserved");assert(rank<=BE.length-newr,"normalized rank bound");
    stats.selected_families++;if(newr>old)stats.strict_graphic_rank_improvements++;
    if(Math.max(0,B.length-BE.length+newr)>Math.max(0,B.length-BE.length+old))stats.strict_positive_improvements++;
  }
  for(let r=1;r<=16;r++){let P=Array.from({length:8},(_,i)=>i===7?0:i),E=new Set(),B=[];for(let i=0;i<8;i++)for(let j=i+1;j<=Math.min(i+2,7);j++)E.add(edge(P[i],P[j]));for(let i=0;i<6;i++)B.push([P[i],P[i+1],P[i+2]]);let n=7;
    for(let i=0;i<r;i++){let parts=[[3,n++],[4,n++],[n++,n++]];for(let a=0;a<3;a++)for(let b=a+1;b<3;b++)for(let x of parts[a])for(let y of parts[b])E.add(edge(x,y));for(let x of parts[0])for(let y of parts[1])for(let z of parts[2])B.push([x,y,z])}
    let es=[...E].map(s=>s.split(",").map(Number)),M=normalize(n,es,B),q=es.length-forestRank(n,es),qs=es.length-forestRank(M.ns,M.NE);
    assert(B.length-q===r-1&&B.length-qs===r,"explicit bound");assert(B.length-rank2(es,B)===r,"explicit top kernel");stats.example_checks++;
  }
  return stats
}
console.log(JSON.stringify(checkLinkNormalization(), null, 2));
