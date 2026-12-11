function runAll(){
 const seed=[[[1,14],[-17,-36]],[[1,24],[-29,-62]],[[1,94],[-113,-244]],[[1,224],[-269,-582]],[[1,264],[-317,-686]],[[1,544],[-653,-1414]]].map(r=>r.map(z=>z.map(BigInt)));
 const ctx=[[[3,2],[1,2]],[[2,1],[2,3]]].map(r=>r.map(z=>z.map(BigInt))),tail=[21n,26n];
 const N=z=>z[0]*z[0]+z[1]*z[1],mul=(z,w)=>[z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]],bar=z=>[z[0],-z[1]],one=[1n,0n];
 const power=(z,n)=>{let u=one;while(n--)u=mul(u,z);return u},bit=(t,i)=>(t>>i)&1,par=t=>{let p=0;while(t){p^=t&1;t>>=1}return p};
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a},assert=(x,s)=>{if(!x)throw Error(s)},prime=p=>{if(p<2n)return false;for(let i=2n;i*i<=p;i++)if(p%i===0n)return false;return true};
 const row=(r,t,a)=>mul([N(r[t]),0n],a?bar(r[1-t]):r[1-t]);
 const incr=(map,k)=>map.set(k,(map.get(k)||0)+1);
 const out=[];
 for(const [L,m] of [[4,1],[4,3],[4,5],[4,7],[6,3]])for(const control of [false,true]){
  let R=seed.slice(0,L).map((r,i)=>[r[0],control&&i%2===0?bar(r[1]):r[1]]);
  let P=R.map(r=>[N(r[0]),N(r[1])/5n]),flat=P.flat();assert(new Set(flat).size===2*L&&flat.every(p=>prime(p)&&p!==5n&&p!==13n&&p!==N(tail)),"private primes");assert(R.every(r=>N(r[1])%5n===0n&&N(r[1])%25n!==0n)&&prime(N(tail)),"shared valuations");
  let Q=R.flat().reduce((q,z)=>q*N(z),N(tail)*65n**BigInt(2*m)),Q0=flat.reduce((q,p)=>q*p,65n*N(tail));
  const coords=[[],[]],index=[new Map(),new Map()],key=(t,k,l,a)=>[t,k,l,a].join(",");
  for(let c=0;c<2;c++)for(let t=0;t<1<<L;t++)if(par(t)===c)for(let k=0;k<=m;k++)for(let l=0;l<=m;l++)if((k+l)%2===c)for(let a=0;a<2;a++){
   let z=R.reduce((z,r,i)=>mul(z,row(r,bit(t,i),a)),a?bar(tail):tail);
   for(let j=0;j<2;j++){let s=j===0?k:l;z=mul(z,mul(power(row(ctx[j],0,a),m-s),power(row(ctx[j],1,a),s)))}
   assert(z[0]%2n===0n&&z[1]%2n!==0n,"integer coordinates");let p={t,k,l,a,z};coords[c].push(p);index[c].set(key(t,k,l,a),p);
  }
  let [A,B]=coords,n=A.length;assert(n===B.length&&n===2**(L-1)*(m+1)**2,"balance");assert(new Set([...A.map(p=>p.z.join(",")),...B.map(p=>p.z.map(x=>-x).join(","))]).size===2*n,"disjoint");
  let normD=(p,q)=>{let d=N([p.z[0]+q.z[0],p.z[1]+q.z[1]]);assert(d%4n===0n&&d>0n,"positive norm");return d/4n};
  let palette=new Set(),angPal=[new Set(),new Set()],rev=B.map(()=>new Set()),minA=n,crossMin=n,crossMax=0,decoderChecks=0,G=0n,hist=new Map(),selected=new Map();
  for(let a of A){let pin=new Set(),cross=new Map();for(let bi=0;bi<n;bi++){let b=B[bi],d=normD(a,b);palette.add(d);pin.add(d);rev[bi].add(d);angPal[+(a.a===b.a)].add(d);if(G!==1n)G=gcd(G,d);
    if(a.a!==b.a){for(let i=0;i<L;i++){let p=P[i][1-bit(a.t,i)];assert((d%p===0n)===(bit(a.t^b.t,i)===1),"private opposite-angle decoder");decoderChecks++}
     let old=cross.get(d);assert(!old||old.t===b.t,"fiber private word");cross.set(d,{t:b.t,count:(old?.count||0)+1});}}
   minA=Math.min(minA,pin.size);crossMin=Math.min(crossMin,cross.size);for(let x of cross.values()){crossMax=Math.max(crossMax,x.count);incr(hist,x.count)}
  }
  let labelExpected=new Map();
  for(let a of A)if(!a.a)for(let i=0;i<L;i++)for(let j=0;j<2;j++){let b=bit(a.t,i),step=1-2*b,k=a.k+(j===0?step:0),l=a.l+(j===1?step:0);if(k<0||k>m||l<0||l>m)continue;let z=index[1].get(key(a.t^(1<<i),k,l,0));assert(z,"selected edge");let d=normD(a,z);incr(selected,d);
   if(!control){let u=(a.t&~(1<<i))|(j<<i),e=j===0?m-1+a.l-a.k+b:m+a.l-b-a.k;assert(e>=0&&e<2*m&&e%2===par(u),"diagonal parity");let F=R.reduce((f,r,h)=>f*N(r[bit(u,h)]),1n);let d0=2n*Q*F*13n**BigInt(e)*5n**BigInt(2*m-1-e);assert(d===d0,"exact selected norm identity");labelExpected.set(d,L*Math.min(e+1,2*m-e,m));}}
  if(!control){assert(selected.size===m*2**L,"selected palette formula");for(let [d,mul] of selected)assert(mul===labelExpected.get(d),"exact selected multiplicity");}
  let radius2=[...A,...B].reduce((r,p)=>N(p.z)>r?N(p.z):r,0n);assert(radius2<Q0**4n,"actual squarefree period");
  out.push({L,m,control,n,K:palette.size,crossPalette:angPal[0].size,samePalette:angPal[1].size,gcd:String(G),minA,minB:Math.min(...rev.map(s=>s.size)),crossMin,crossMaxFiber:crossMax,crossFiberHistogram:Object.fromEntries(hist),decoderChecks,selectedEdges:[...selected.values()].reduce((a,b)=>a+b,0),selectedPalette:selected.size,selectedMax:Math.max(...selected.values()),selectedHistogram:Object.fromEntries([...selected.values()].reduce((map,n)=>(incr(map,n),map),new Map())),rawRadius2:String(radius2),Q:String(Q),Q0:String(Q0),completeEdges:n*n});
 }
 return out;
}
console.log(JSON.stringify(runAll(),null,2));
