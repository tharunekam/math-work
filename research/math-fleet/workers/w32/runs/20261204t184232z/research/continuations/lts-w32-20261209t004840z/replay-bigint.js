function replay(){
 const primes=[5,13,17,101,109,113],factors=[[2,1],[3,2],[4,1],[10,1],[10,3],[8,7]],q=primes.reduce((a,b)=>a*BigInt(b),1n),W=[0,24,40,48,3,27,43,51,5,29,45,53,6,30,46,54];
 const gcd=(a,b)=>{while(b!==0n){[a,b]=[b,a%b]}return a<0n?-a:a},abs=a=>a<0n?-a:a, mod=(a,b)=>((a%b)+b)%b,cmp=(a,b)=>a<b?-1:a>b?1:0,norm=([x,y])=>x*x+y*y;
 const makeG=(w,mask=63)=>{let x=1n,y=0n;for(let t=0;t<6;t++)if(mask&(1<<t)){let [a,b]=factors[t].map(BigInt);if(w&(1<<t))b=-b;[x,y]=[a*x-b*y,b*x+a*y]}return[x,y]};
 const multiply=([x,y],[a,b])=>[a*x-b*y,a*y+b*x],key=p=>p.map(String).join(":"),res=(p,g)=>{let [x,y]=p,[a,b]=g,n=norm(g);return key([mod(x*a+y*b,n),mod(y*a-x*b,n)])};
 const scopes=[];
 for(let [R,h] of [[8,8],[12,16],[16,32]])for(let mode of ["quotient","physical-strip"])scopes.push({R,h,mode,words:W,t:0});
 for(let [R,h] of [[12,24],[16,48],[24,96]])scopes.push({R,h,mode:"one-erasure-strip",words:[0,27,45,54],t:1});
 const out=[];let total=0,checks=0,erasedEdges=0;
 for(const {R,h,mode,words,t} of scopes){
  const C=[[],[]],points=[[],[]];
  for(const w of words){let g=makeG(w);for(let color=0;color<2;color++){
   let c=[];for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++){let p=[BigInt(x),BigInt(y)],N=norm(p);if(N>BigInt(R*R)||mod(BigInt(x+y),2n)!==BigInt(color))continue;let bad=primes.filter(z=>N%BigInt(z)===0n).length;if(bad>(color===1?t:0))continue;let z=multiply(g,p);let order=mode==="quotient"?mod(p[0]+2n*p[1],7n):abs(z[1]);c.push({p,z,N,order})}
   c.sort((a,b)=>cmp(a.order,b.order)||cmp(a.N,b.N)||cmp(a.p[0],b.p[0])||cmp(a.p[1],b.p[1]));if(c.length<h)throw Error("quota");let selected=c.slice(0,h);C[color].push(selected);points[color].push(...selected.map(z=>key(z.z)))
  }}
  let n=words.length*h;if(new Set(points.flat()).size!==2*n)throw Error("disjoint");
  let L=new Set(),G=0n,small=0,large=0,rs=[],pins=[],fiberMax=0,ordered=0,ms=[],maxNorm=0n,scopeErased=0;
  for(let i=0;i<words.length;i++){let row=new Set(),pin=new Map(),bound=0;
   for(let j=0;j<words.length;j++){let mask=words[i]^words[j],e=primes.reduce((a,p,k)=>mask&(1<<k)?a*BigInt(p):a,1n),alpha=makeG(words[i],mask),beta=makeG(words[j],mask),u=C[0][i],v=C[1][j],rr=new Set(u.map(x=>res(x.p,beta))).size,ss=new Set(v.map(x=>res(x.p,alpha))).size;let diff=new Set(),local=new Set();if(e>BigInt(R*R))large++;else small++;bound+=h*(rr+ss)-rr*ss;
    for(let a=0;a<h;a++){let seen=new Map();for(let b=0;b<h;b++){let X=u[a].z,Y=v[b].z,k=norm(X)+norm(Y)-2n*(X[0]*Y[0]+X[1]*Y[1]);if(k<=0n)throw Error("zero");let ea=q/gcd(q,k);if(e%ea!==0n)throw Error("unexpected uncovered slot");let lost=primes.filter(p=>e/ea%BigInt(p)===0n).length;if(lost>t)throw Error("erasure");if(lost)scopeErased++;if(!primes.slice(0,3).some(p=>k%BigInt(p)===0n)||!primes.slice(3).some(p=>k%BigInt(p)===0n))throw Error("coverage");let r=res(v[b].p,alpha);if(seen.has(k)&&seen.get(k)!==r)throw Error("residue");seen.set(k,r);diff.add(key([X[0]-Y[0],X[1]-Y[1]]));local.add(k);L.add(k);G=gcd(G,k);if(a===0)pin.set(k,(pin.get(k)||0)+1);checks++}}
    if(diff.size<h*(rr+ss)-rr*ss)throw Error("cell");for(let k of local){if(row.has(k))throw Error("erasure code overlap");row.add(k)}
   }rs.push(row.size);ms.push(bound);pins.push(pin.size);for(let k of pin.values()){fiberMax=Math.max(fiberMax,k);ordered+=k*(k-1)}
  }
  for(let p of C.flat(2)){let k=norm(p.z);if(k>maxNorm)maxNorm=k}total+=n*n;erasedEdges+=scopeErased;out.push({mode,R,h,n,K:L.size,gcd:Number(G),smallWordPairs:small,largeWordPairs:large,minRowPalette:Math.min(...rs),minPin:Math.min(...pins),maxFiberFirstPins:fiberMax,orderedFirstPins:ordered,minDiffCellSum:Math.min(...ms),maxNorm:Number(maxNorm),erasedEdges:scopeErased});
 }
 return{results:out,total,checks,erasedEdges}
}
console.log(JSON.stringify(replay(),null,2));
