/* Exact cubic support compression audit; run with node. */
function audit() {
  const C={graphs:0,irregular:0,high_entry_checks:0,energy_checks:0,positive_energy:0,compression_checks:0,strict_compressions:0,strict_multiple_high:0,strict_shared_leave:0,zero_factor_checks:0,strict_zero_factor:0,full_rank_checks:0,graph_band_controls:0,nonempty_high_leave_controls:0,scalar_checks:0};
  const strict=[];
  function assert(b,m){if(!b)throw Error(m)}
  function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let t=a%b;a=b;b=t}return a}
  function basis(M,H){let vs=[],piv=[],idx=[];for(const j of H){let x=M.map(row=>BigInt(row[j]));for(let t=0;t<vs.length;t++){const p=piv[t],v=vs[t],c=x[p];if(c===0n)continue;const b=v[p];for(let i=0;i<x.length;i++)x[i]=b*x[i]-c*v[i];let g=0n;for(const y of x){g=gcd(g,y);if(g===1n)break}if(g>1n)x=x.map(y=>y/g)}let p=x.findIndex(y=>y!==0n);if(p<0)continue;let g=0n;for(const y of x){g=gcd(g,y);if(g===1n)break}if(g>1n)x=x.map(y=>y/g);idx.push(j);vs.push(x);piv.push(p)}return idx}
  function graphData(A){let n=A.length,ns=A.map(row=>row.flatMap((b,i)=>b?[i]:[])),g=ns.map(x=>x.length),d=Math.min(...g);let A2=Array.from({length:n},()=>Array(n).fill(0));for(let v=0;v<n;v++)for(const w of ns[v])for(const x of ns[w])A2[v][x]++;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(A2[i][j]>1)return null;let L=A2.map((row,i)=>row.flatMap((x,j)=>x===0&&i!==j?[j]:[]));let A3=Array.from({length:n},()=>Array(n).fill(0));for(let v=0;v<n;v++)for(const w of ns[v])for(let x=0;x<n;x++)A3[v][x]+=A2[w][x];return {A,n,ns,g,d,A2,A3,L,high:g.flatMap((x,i)=>x===d+1?[i]:[]),maxL:Math.max(...L.map(x=>x.length))}}
  function inspect(data,polys,marks=null,tag="atlas-labeled"){const {A,n,ns,g,d,A2,A3,L,high,maxL}=data;C.graphs++;if(g.some(x=>x!==d))C.irregular++;if(n===d*d+Math.floor(d/2)||n===d*d+Math.floor(d/2)+1)C.graph_band_controls++;if(high.some(v=>L[v].length>0))C.nonempty_high_leave_controls++;
    for(const [a,b,c] of polys){const K=d+a-1,R=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>A3[i][j]+a*A2[i][j]+b*A[i][j]+(i===j?c:0)-K-(g[i]-d)-(g[j]-d)));
      for(const v of high){let e=0;for(let i=0;i<n;i++){if(i!==v){let al=L[v].reduce((s,w)=>s+A[i][w],0);assert(R[i][v]===(d+b)*A[i][v]-al-a*(L[v].includes(i)?1:0),"entry");C.high_entry_checks++}e+=R[i][v]**2}assert(e>=L[v].length*(d-L[v].length),"energy");C.energy_checks++;if(L[v].length>0&&d>L[v].length)C.positive_energy++;if(L[v].length===0){assert(A3[v][v]===d+1&&(d+1)%2===0,"zero leave triangle parity");for(let i=0;i<n;i++)assert(R[i][v]===(d+b)*A[i][v]+(i===v?a*d+c:0),"zero column")}}
      const subsets=marks??[...new Set(L.filter((_,i)=>high.includes(i)).map(x=>x.length).filter(x=>x>0))].map(T=>({T,H:high.filter(v=>L[v].length>0&&L[v].length<=T)}));
      for(const {T,H} of subsets){if(!H.length)continue;assert(H.every(v=>high.includes(v)&&L[v].length>=1&&L[v].length<=T),"mark");const I=basis(R,H),S=new Set(I.flatMap(v=>[v,...L[v]])),U=new Set([...S].flatMap(w=>[w,...ns[w]]));assert(S.size<=I.length*(T+1),"star cardinal");for(const v of H)for(let x=0;x<n;x++)if(!U.has(x))assert(R[x][v]===0,"span support");for(const v of H)for(const w of L[v]){let ordinary=ns[w].filter(x=>x!==v&&!L[v].includes(x));assert(ordinary.length>=d-L[v].length,"transport count");for(const x of ordinary)assert(!A[x][v]&&R[x][v]<0&&U.has(x),"transport entry");if(!S.has(w))assert(ns[w].filter(x=>U.has(x)).length<=2*S.size,"neighbor capacity")}
        C.compression_checks++;
        if(n<=6){const full=basis(R,Array.from({length:n},(_,i)=>i));assert(I.length<=full.length,"basis rank");C.full_rank_checks++}
        if(d>T+2*S.size){for(const v of H)assert(L[v].every(w=>S.has(w)),"strict support");assert(H.length<=S.size*maxL,"strict packing");C.strict_compressions++;if(H.length>1)C.strict_multiple_high++;if(H.some((v,i)=>H.slice(i+1).some(w=>L[v].some(z=>L[w].includes(z)))))C.strict_shared_leave++;if(strict.length<12)strict.push({tag,n,d,T,H,I,S:[...S].sort((x,y)=>x-y),leave_neighbors:H.map(v=>L[v]),polynomial:[a,b,c],gap:[T+2*S.size,d]})}
        if(d>T+2*I.length*(T+1))assert(H.length<=I.length*(T+1)*maxL,"finite alternative");
      }
      let Z=high.filter(v=>!L[v].length);if(n>100&&(b!==-d||c!==-a*d))Z=Z.slice(0,5);
      if(Z.length){const I=basis(R,Z);C.zero_factor_checks++;if(Z.length>I.length&&d+1>2*I.length){assert(b===-d&&c===-a*d,"zero factor");C.strict_zero_factor++}}
    }
  }
  for(let n=2;n<=6;n++){let edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);for(let m=0;m<2**edges.length;m++){let A=Array.from({length:n},()=>Array(n).fill(0));for(let k=0;k<edges.length;k++)if((m>>k)&1){let [i,j]=edges[k];A[i][j]=A[j][i]=1}let data=graphData(A);if(!data)continue;let d=data.d;inspect(data,[[0,0,0],[1,-d,-d],[-2,-d,2*d],[2,1,-1]])}}
  for(const q of [7,11,17,23]){let pts=[];for(let i=0;i<q;i++)for(let j=0;j<q;j++)pts.push([1,i,j]);for(let i=0;i<q;i++)pts.push([0,1,i]);pts.push([0,0,1]);let n=pts.length,A=pts.map((x,i)=>pts.map((y,j)=>i!==j&&x.reduce((s,v,k)=>s+v*y[k],0)%q===0?1:0));let base=graphData(A);assert(base&&base.d===q,"polarity");inspect(base,[[0,-q,0],[-2,-q,2*q]],[],"polarity-"+q);let selected=null;
    for(const x of base.high){for(const y of base.ns[x])if(base.high.includes(y)&&base.ns[x].some(v=>v!==y&&base.g[v]===q+1&&base.L[v].length===0)){selected=[x,y];break}if(selected)break}
    assert(selected,"deleted edge");let [x,y]=selected;A[x][y]=A[y][x]=0;let data=graphData(A);assert(data&&data.d===q,"deleted polarity");let H=data.high.filter(v=>data.L[v].length===1&&data.L[v][0]===y);assert(H.length,"strict high control");let marked=[{T:1,H:H.slice(0,1)},{T:1,H:H.slice(0,Math.min(H.length,3))}];inspect(data,[[0,-q,0],[-2,-q,2*q]],marked,"edge-deleted-polarity-"+q)
  }
  for(let d=3;d<=200;d+=2)for(let a=-20;a<=20;a++){let q=d+a-1;if(q>=0&&q<=d&&q%2===0){assert(a<=0&&a%2===0,"low parity");C.scalar_checks++}}
  assert(C.strict_compressions>0&&C.strict_multiple_high>0&&C.strict_shared_leave>0&&C.strict_zero_factor>0,"missing strict positive controls");return {scope:"Exact integer matrix arithmetic and primitive BigInt column elimination over Q. All labeled C4-free graphs of orders 2..6 plus polarity and edge-deleted polarity controls. No large nearest-band realization; repeated polynomial/marking checks overlap.",counts:C,strict_controls:strict,passed:true};
}
const first=audit(), second=audit();
if(JSON.stringify(first)!==JSON.stringify(second)) throw Error('nondeterministic audit');
console.log(JSON.stringify({...first,repeat_byte_identical:true},null,2));
