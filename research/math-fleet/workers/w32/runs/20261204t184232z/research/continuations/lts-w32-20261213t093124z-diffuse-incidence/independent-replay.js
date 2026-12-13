function independentReplay(cases){
  const assert=(v,msg)=>{if(!v)throw Error(msg)};
  const N=(x,y)=>x*x+y*y;
  function gcd(a,b){return b===0n?(a<0n?-a:a):gcd(b,a%b)}
  function cmul(z,w){return [z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]]}
  function divide(z,w){
    const q=N(...w), x=z[0]*w[0]+z[1]*w[1], y=z[1]*w[0]-z[0]*w[1];
    assert(x%q===0n&&y%q===0n,"exact Gaussian division");
    return[x/q,y/q];
  }
  function rep(p){
    for(let a=Math.floor(Math.sqrt(p));a>0;a--){let b=Math.floor(Math.sqrt(p-a*a));if(b>0&&a*a+b*b===p)return[BigInt(a),BigInt(b)]}
    throw Error("representation");
  }
  const add=(m,k,v=1)=>m.set(k,(m.get(k)||0)+v);
  const mod=(x,p)=>(x%p+p)%p;
  function inverse(x,p){let a=x,b=p,u=1n,v=0n;while(b){let q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v]}assert(a===1n,"inverse");return mod(u,p)}
  let totalEdges=0,totalPrimeChecks=0,totalVectors=0,totalOutlierChecks=0;
  const records=[];
  for(const c of cases){
    const {s,n,k,d,mode,ps}=c, G=c.G.map(BigInt), P=BigInt(c.P);
    const gs=ps.map(rep);
    assert(N(...G)===P&&gs.reduce(cmul,[1n,0n]).every((v,i)=>v===G[i]),"product");
    const groups=mode==="single"?ps.map((_,i)=>[i]):Array.from({length:k},(_,i)=>[i,i+k]);
    const L=groups.length*d, defect=new Map();
    for(let i=0;i<L;i++)defect.set(Math.trunc((i+1)*n/(L+1)),groups[Math.trunc(i/d)]);
    const pts=[0,1].map(col=>Array.from({length:n},(_,i)=>{
      let x=Math.floor(i/s)-s, y=2*(i%s)-s+((col-x+s)%2+2)%2;
      let z=cmul(G,[BigInt(x),BigInt(y)]);
      if(defect.has(i)){
        const den=defect.get(i).map(j=>gs[j]).reduce(cmul,[1n,0n]), w=divide(G,den);
        z=[z[0]+w[0],z[1]+w[1]];
      }
      return z;
    }));
    assert(new Set(pts.flat().map(v=>v.join("/"))).size===2*n,"disjoint");
    let R2=0n;
    for(const p of pts.flat())if(N(...p)>R2)R2=N(...p);
    assert(R2===BigInt(c.R2),"radius");
    const vec=new Map();
    for(const a of pts[0])for(const b of pts[1])add(vec,(a[0]-b[0])+"/"+(a[1]-b[1]));
    const palette=new Map(), bad=ps.map(()=>0);
    let g=0n, edges=0;
    for(const [v,m] of vec){const [x,y]=v.split("/").map(BigInt), q=N(x,y);add(palette,q,m);edges+=m;g=gcd(g,q);for(let j=0;j<ps.length;j++)if(q%BigInt(ps[j]))bad[j]+=m}
    assert(edges===n*n&&g===BigInt(c.primitiveContent)&&palette.size===c.actualPalette,"complete palette");
    for(let j=0;j<ps.length;j++){
      assert(bad[j]===c.local[j].badEdges,"prime incidence");
      const p=BigInt(ps[j]), [a,b]=gs[j], r=mod(-a*inverse(b,p),p);
      for(let col=0;col<2;col++){
        const m=new Map();let line=0;
        for(const [x,y] of pts[col]){let u=mod(x+r*y,p),v=mod(x-r*y,p);add(m,u+"/"+v);if(u===0n)line++}
        assert(line===c.local[j][col?"commonLineB":"commonLineA"]&&Math.max(...m.values())===c.local[j][col?"maxAtomB":"maxAtomA"],"local atom histogram");
      }
    }
    const ix=Array.from(defect.keys()).find(i=>defect.get(i).includes(ps.length-1));
    const pinned=[0,1].map(col=>{
      const [x,y]=pts[col][ix], D=new Set();
      for(let j=0;j<n;j++)if(!defect.has(j)){const [u,v]=pts[1-col][j];D.add(N(x-u,y-v));totalOutlierChecks++}
      return D.size;
    });
    assert(pinned.every((x,i)=>x===c.outlierPinnedPalettes[i]),"outlier palette");
    const threshold=4n*R2<P*BigInt(ps[ps.length-1]);
    assert(threshold===c.threshold&&(!threshold||pinned.every(x=>x===c.core)),"threshold");
    totalEdges+=edges;totalPrimeChecks+=vec.size*ps.length;totalVectors+=vec.size;
    records.push({n,mode,actualPalette:palette.size,distinctVectors:vec.size,weightedEdges:edges,primitiveContent:g.toString(),bad,pinned});
  }
  return {cases:records.length,totalEdges,totalPrimeChecksOnDistinctVectors:totalPrimeChecks,totalVectors,totalOutlierChecks,records};
}
const fs = require("fs");
const path = require("path");
console.log(JSON.stringify(independentReplay(JSON.parse(fs.readFileSync(path.join(__dirname,"results.json"),"utf8"))),null,2));
