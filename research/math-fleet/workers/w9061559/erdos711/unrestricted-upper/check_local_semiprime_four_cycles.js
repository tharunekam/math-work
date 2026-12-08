/* Exact finite arithmetic audit; not Lean. Run with node. */
function audit(){
  let seed=0x711c4;
  const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;};
  const ck=(b,msg)=>{if(!b)throw Error(msg);};
  const stats={exhaustiveGraphs:0,denseGraphs:0,syntheticSiteFamilies:0,arithmeticFamilies:0,arithmeticRows:0,arithmeticSites:0,phaseLabels:0,siteTripleChecks:0,siteQuadrupleChecks:0,bruteCycleChecks:0,codegreeIdentities:0,highDensityGraphs:0,globalFirstAlternative:0,globalSecondAlternative:0,prunedFirstAlternative:0,prunedSecondAlternative:0,prunedSites:0,prunedIncidences:0,hugeOffsetFamilies:0,negativeControls:0,failures:0};
  const choose=(n,k)=>{let v=1n;for(let i=0;i<k;i++)v=v*BigInt(n-i)/BigInt(i+1);return n>=k?v:0n;};
  function graph(z,edges,brute=false){
    let A=Array.from({length:z},()=>new Uint8Array(z)),deg=Array(z).fill(0);
    for(const [i,j] of edges){ck(i>=0&&j>=0&&i<z&&j<z&&i!==j&&!A[i][j],"non-simple graph");A[i][j]=A[j][i]=1;deg[i]++;deg[j]++;}
    let S=0,twice=0;
    for(let i=0;i<z;i++)for(let j=i+1;j<z;j++){let b=0;for(let l=0;l<z;l++)b+=A[i][l]*A[j][l];S+=b;twice+=b*(b-1)/2;}
    ck(S===deg.reduce((s,d)=>s+d*(d-1)/2,0)&&twice%2===0,"codegree identity");
    stats.codegreeIdentities++;
    let c=twice/2;
    if(brute){
      let C=0;
      for(let a=0;a<z;a++)for(let b=a+1;b<z;b++)for(let d=b+1;d<z;d++)for(let e=d+1;e<z;e++){
        C+=A[a][b]*A[b][d]*A[d][e]*A[e][a];
        C+=A[a][b]*A[b][e]*A[e][d]*A[d][a];
        C+=A[a][d]*A[d][b]*A[b][e]*A[e][a];
      }
      ck(c===C,"four-cycle brute count");stats.bruteCycleChecks++;
    }
    const Z=BigInt(z),E=BigInt(edges.length),C=BigInt(c);
    if(Z>=2n&&E*E>=4n*Z**3n){
      stats.highDensityGraphs++;ck(4n*Z**4n*C>=E**4n,"dense graph inequality");
    }
    ck(Z**3n<=27n*choose(z,3)+8n,"cubic moment majorant");
    return {z:Z,e:E,c:C};
  }
  function global(g){
    const s=BigInt(g.length),I=g.reduce((t,x)=>t+x.e,0n),M=g.reduce((t,x)=>t+x.z**3n,0n),C=g.reduce((t,x)=>t+x.c,0n);
    if(!I)return;
    if(I**2n<=16n*s*M)stats.globalFirstAlternative++;
    else {stats.globalSecondAlternative++;ck(I**12n<=2n**18n*M**4n*C**3n*s**5n,"global alternative");}
    const Z=(2n*M+I-1n)/I,lo=g.filter(x=>x.z<=Z),J=lo.reduce((t,x)=>t+x.e,0n),CL=lo.reduce((t,x)=>t+x.c,0n);
    ck(4n*(I-J)<=I,"pruned incidence bound");
    stats.prunedSites+=g.length-lo.length;stats.prunedIncidences+=Number(I-J);
    if(I**2n<=64n*s*M)stats.prunedFirstAlternative++;
    else {stats.prunedSecondAlternative++;ck(I**12n<=2n**30n*M**4n*CL**3n*s**5n,"pruned alternative");}
  }
  for(let z=0;z<=6;z++){
    const pairs=[];for(let i=0;i<z;i++)for(let j=i+1;j<z;j++)pairs.push([i,j]);
    for(let mask=0;mask<2**pairs.length;mask++){
      graph(z,pairs.filter((_,i)=>(mask>>>i)&1),true);stats.exhaustiveGraphs++;
    }
  }
  for(let t=0;t<36;t++){
    const z=20+rand(91),prob=20+rand(81),edges=[];
    for(let i=0;i<z;i++)for(let j=i+1;j<z;j++)if(rand(100)<prob)edges.push([i,j]);
    graph(z,edges,z<=35);stats.denseGraphs++;
  }
  const complete=z=>{const e=[];for(let i=0;i<z;i++)for(let j=i+1;j<z;j++)e.push([i,j]);return graph(z,e);};
  const g2=complete(2),g12=complete(12),g80=complete(80),g300=complete(300),g400=complete(400);
  for(const g of [[g80],[g300,g300],[g400,g400,g400],[...Array(5000).fill(g2),g12],[...Array(40000).fill(g12),g400],[...Array(100).fill(g300),g400]]){
    global(g);stats.syntheticSiteFamilies++;
  }
  function isPrime(p){for(let i=2;i*i<=p;i++)if(p%i===0)return false;return p>1;}
  const primesSmall=[31,37,41,43,47],primesBig=Array.from({length:283},(_,i)=>1009+i).filter(isPrime);
  const mod=(a,p)=>((a%p)+p)%p;
  for(let t=0;t<140;t++){
    const P=t<132?primesSmall:primesBig,X=P[P.length-1]**2,k=4+rand(t<132?7:13),H=BigInt(X*k);
    const min=BigInt(P[0]);ck(H-1n<min**3n,"CRT span");
    const huge=t%5===0,base=huge?-(10n**85n)+BigInt(t):BigInt(rand(10000)-5000);
    if(huge)stats.hugeOffsetFamilies++;
    const map=new Map(),labels=new Map(),mode=t%4;let rows=0;
    const anchor=base+H/4n;
    function label(p,a){
      const key=p+":"+String(mod(a,BigInt(p)));
      if(!labels.has(key))labels.set(key,{p,a:mod(a,BigInt(p))});
      return key;
    }
    for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){
      const d=P[i]*P[j];if(2*d<=X|| (mode!==0&&rand(5)===0))continue;
      let a=base+(mode===0?mod(anchor-base,BigInt(d)):mode===1?mod(-base,BigInt(d)):BigInt(rand(d)));
      if(mode===3)a=base+BigInt(rand(d));
      const u=label(P[i],a),v=label(P[j],a);
      for(let h=0;h<k;h++){
        const x=a+BigInt(h*d);ck(x>=base&&x<base+H,"row outside common window");
        if(!map.has(x))map.set(x,[]);map.get(x).push([u,v]);
      }
      rows++;
    }
    if(!rows)continue;
    stats.arithmeticFamilies++;stats.arithmeticRows+=rows;stats.arithmeticSites+=map.size;stats.phaseLabels+=labels.size;
    const triples=new Map(),quads=new Map(),graphs=[];
    let total=0n,M=0n;
    for(const [x,edges] of map){
      const V=[...new Set(edges.flat())].sort();
      ck(new Set(V.map(v=>labels.get(v).p)).size===V.length,"two residues of one prime");
      for(const v of V){const l=labels.get(v);ck(mod(x,BigInt(l.p))===l.a,"phase mismatch");}
      for(let i=0;i<V.length;i++)for(let j=i+1;j<V.length;j++)for(let l=j+1;l<V.length;l++){
        const key=[V[i],V[j],V[l]].join("|");ck(!triples.has(key),"triple repeated");triples.set(key,x);stats.siteTripleChecks++;
        if(V.length<=12)for(let h=l+1;h<V.length;h++){const q=[V[i],V[j],V[l],V[h]].join("|");ck(!quads.has(q),"quad repeated");quads.set(q,x);stats.siteQuadrupleChecks++;}
      }
      const pos=new Map(V.map((v,i)=>[v,i]));
      const g=graph(V.length,edges.map(([u,v])=>[pos.get(u),pos.get(v)]),V.length<=12);
      graphs.push(g);total+=g.e;M+=g.z**3n;
    }
    ck(total===BigInt(rows*k),"incidence double count");
    ck(BigInt(triples.size)<=choose(labels.size,3)&&M<=27n*choose(labels.size,3)+8n*BigInt(map.size),"CRT moments");
    global(graphs);
  }
  try {graph(2,[[0,1],[0,1]]);throw Error("not rejected");}catch(e){ck(e.message==="non-simple graph","wrong negative control");stats.negativeControls++;}
  const prod=31n*37n*41n;
  ck([31n,37n,41n].every(p=>prod%p===0n)&&prod!==0n,"span control");stats.negativeControls++;
  ck(stats.globalSecondAlternative>0&&stats.prunedSecondAlternative>0&&stats.prunedSites>0,"unexercised branch");
  return stats;
}
console.log(JSON.stringify(audit(),null,2));
