function run(records) {
  const add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d],conj=([a,b])=>[a-b,-b],N=([a,b])=>a*a-a*b+b*b;
  const gcd=(a,b)=>b?gcd(b,a%b):a, key=([a,b])=>`${a},${b}`,unkey=s=>s.split(",").map(Number), mod=(a,q)=>((a%q)+q)%q;
  const res=(z,g)=>key(mul(z,conj(g)).map(a=>mod(a,N(g))));
  const hash=vs=>{let h=14695981039346656037n;for(const v of [...vs].sort((a,b)=>a-b))for(const c of `${v}\n`)h=BigInt.asUintN(64,(h^BigInt(c.charCodeAt(0)))*1099511628211n);return h.toString(16).padStart(16,"0")};
  function hist(T){let d=new Map(),e=new Map();for(const x of T)for(const y of T){let k=key(sub(x,y));d.set(k,(d.get(k)||0)+1)}
    const ds=[...d].map(([k,v])=>[unkey(k),v]);for(const [x,m] of ds)for(const [y,n] of ds){let k=key(add(x,y));e.set(k,(e.get(k)||0)+m*n)}return [...e].map(([k,v])=>[unkey(k),v]);}
  const unique=new Map();for(const r of records)for(let j=0;j<r.qs.length;j++)unique.set(r.qs[j],[r.gs[j],r.seeds[j]]);
  let moments=[];
  for(const [q,[g,T]] of [...unique].sort((a,b)=>a[0]-b[0])){
    let h=hist(T), summary=[];
    for(const z of [g,conj(g)]){
      let total=Array(10).fill(0n),classes=new Map();
      for(const [[a,b],m] of h){const A=BigInt(a),B=BigInt(b),v=BigInt(m),moms=[1n,A,B,A*A,A*B,B*B,A*A*A,A*A*B,A*B*B,B*B*B].map(t=>t*v),r=res([a,b],z);
        if(!classes.has(r))classes.set(r,Array(10).fill(0n));let arr=classes.get(r);for(let i=0;i<10;i++){arr[i]+=moms[i];total[i]+=moms[i]}}
      if(classes.size!==q)throw Error("residue count");for(const arr of classes.values())for(let i=0;i<10;i++)if(BigInt(q)*arr[i]!==total[i])throw Error("conditional moment");
      summary.push({classes:classes.size,checks:10*classes.size,total:total.map(String)});
    }
    if(summary[0].total[0]!==String(BigInt(q)**4n))throw Error("quadruples");
    moments.push({q,support:h.length,orientations:summary});
  }
  const r=records.find(x=>x.qs.join(",")==="7,13,19"),P=r.qs.reduce((a,b)=>a*b,1),n=(P-1)/2;
  const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]],configs=[];
  function palette(A,B){
    const labels=new Set();for(const [x,y] of A)for(const [a,b] of B){const u=x-a,v=y-b;labels.add(u*u-u*v+v*v)}
    if(labels.has(0))throw Error("overlap");let g=0;for(const L of labels)g=gcd(g,L);
    return {K:labels.size,gcd:g,X:Math.max(...labels),hash:hash(labels)};
  }
  for(const order of perms)for(let mask=0;mask<4;mask++){
    const gs=order.map((i,j)=>j&&((mask>>(j-1))&1)?conj(r.gs[i]):r.gs[i]);
    const Ts=order.map((i,j)=>j&&((mask>>(j-1))&1)?r.seeds[i].map(conj):r.seeds[i]);
    const ws=gs.map((g,j)=>gs.reduce((w,h,i)=>i===j?w:mul(w,i<j?h:conj(h)),[1,0]));
    let W=[[0,0,0]];
    for(let j=0;j<3;j++)W=W.flatMap(([x,y,p])=>Ts[j].map((t,i)=>{let [a,b]=mul(ws[j],t);return [x+a,y+b,p^(i%2)]}));
    if(new Set(W.map(([a,b])=>key([a,b]))).size!==P)throw Error("injectivity");
    let m=Math.max(...W.map(([a,b])=>Math.max(Math.abs(a),Math.abs(b)))),side=4*m+1,counts=new Int32Array(side*side);
    for(const [x,y] of W)for(const [a,b] of W)counts[(x-a+2*m)*side+(y-b+2*m)]++;
    let E=0,vec=0;for(const c of counts){E+=c*c;if(c)vec++}
    let chain=new Map([["0,0",1]]);
    for(let j=0;j<3;j++){let g=gs[j],q=N(g),h=hist(Ts[j]),next=new Map();for(const [k,m] of chain){let x=unkey(k);for(const [e,z] of h){let v=mul(sub(mul(conj(g),x),e),conj(g));if(v.some(a=>a%q))continue;let y=key(v.map(a=>a/q));next.set(y,(next.get(y)||0)+m*z)}}chain=next}
    const carry=chain.get("0,0");if(carry!==E)throw Error("energy");
    let A=W.filter(z=>!z[2]),B=W.filter(z=>z[2]);A.pop();if(A.length!==n||B.length!==n)throw Error("parity");
    const palettes={digit:palette(A,B)};
    const half=z=>z[0]>0||z[0]===0&&z[1]>0;
    A=W.filter(half);B=W.filter(z=>!half(z)&&(z[0]!==0||z[1]!==0));if(A.length!==n||B.length!==n)throw Error("antipodal");
    palettes.antipodal=palette(A,B);
    for(const [name,f] of [["x",z=>mod(z[0],2)],["y",z=>mod(z[1],2)],["sum",z=>mod(z[0]+z[1],2)]]){
      A=W.filter(z=>!f(z));B=W.filter(z=>f(z));if(A.length===n+1&&B.length===n)A.pop();else if(B.length===n+1&&A.length===n)B.pop();else continue;
      palettes[name]=palette(A,B);
    }
    configs.push({order:order.map(i=>r.qs[i]),mask,n,E,carry,vec,radius2:Math.max(...W.map(N)),palettes});
  }
  return {moments,configs};
}
const fs=require('fs'); console.log(JSON.stringify(run(JSON.parse(fs.readFileSync(process.argv[2]||'../lts-w32-20261214t004948z-eisenstein-difference/variable_radix.json','utf8')))));
