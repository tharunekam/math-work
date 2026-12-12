function replay(){
 const abs=x=>x<0n?-x:x, N=z=>z[0]*z[0]+z[1]*z[1], mul=(x,y)=>[x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]], gcd=(x,y)=>{x=abs(x);y=abs(y);while(y!==0n){const t=x%y;x=y;y=t}return x};
 const factors=q=>{if(q<2n)return null;const f=[];for(let d=2n;d*d<=q;d=d===2n?3n:d+2n){if(q%d)continue;q/=d;if(d%4n!==1n||q%d===0n)return null;f.push(d)}if(q>1n){if(q%4n!==1n)return null;f.push(q)}return f};
 const seed=[[1n,2n],[3n,2n],[1n,4n],[5n,2n],[1n,6n],[5n,4n],[7n,2n],[5n,6n]];
 const rows=[];let checked=0,denominatorChecks=0;
 function analyze(W){
  const Q=W.map(N),primeCounts=new Map(),F=Q.map(factors);for(const fs of F)for(const p of fs)primeCounts.set(p,(primeCounts.get(p)||0)+1);
  const privateProducts=F.map(fs=>fs.filter(p=>primeCounts.get(p)===1).reduce((a,b)=>a*b,1n));
  const L=new Set(), decoded=new Set(), pinned=new Map(), goodPairs=new Set();let M=1n;for(const q of Q)M=M/gcd(M,q)*q;
  const n=2*W.length;let spectrumGcd=0n;
  for(let i=0;i<W.length;i++)for(let j=0;j<W.length;j++)for(const e of [-1n,1n])for(const f of [-1n,1n]){
   const [x,y]=W[i],[u,v]=W[j], p=Q[i],q=Q[j], num=p+q+2n*(x*u+e*f*y*v),den=p*q,g=gcd(num,den),r=num/g,s=den/g,key=r+"/"+s;
   if(M*M%s)throw Error("scale");spectrumGcd=gcd(spectrumGcd,r*(M*M/s));L.add(key);checked++;
   if(i===0&&e===1n)pinned.set(key,(pinned.get(key)||0)+1);
   if(i!==j&&gcd(s,privateProducts[i])>1n&&gcd(s,privateProducts[j])>1n){decoded.add(key);goodPairs.add(Math.min(i,j)+","+Math.max(i,j));}
   // At a fixed pin with P ell reduced to R/S, S divides target norm,
   // and if q>=p then q<=9 p S^2.
   const g2=gcd(p*r,s),R=p*r/g2,S=s/g2;
   if(q%S!==0n||R%2n!==0n||S%2n!==1n||R===S)throw Error("pin denominator");
   if(q>=p&&q>9n*p*S*S)throw Error("denominator bound");denominatorChecks++;
  }
  return {n,K:L.size,pinned:pinned.size,maxFiber:Math.max(...pinned.values()),gcd:String(spectrumGcd),periodDigits:String(M).length,privateDecodedLabels:decoded.size,privateDecodedPairs:goodPairs.size,privateNormClasses:privateProducts.filter(p=>p>1n).length,activePrimes:primeCounts.size};
 }
 for(let h=2;h<=8;h++){
  let a=[1n,0n];for(const z of seed.slice(0,h))a=mul(a,z);a=a.map(abs);const P=N(a);const W=[a],used=new Set([P]);
  // Mask bit order matches lexicographic word order in the committed producer.
  for(let mask=0;mask<2**h;mask++){let w=[1n,0n];for(let i=0;i<h;i++){let [x,y]=seed[i];if(mask&(1<<(h-i-1)))y=-y;w=mul(w,[x,y]);}
   const [x,y]=w;for(const [u,v] of [[x-y,x+y],[-x-y,x-y],[y-x,-x-y],[x+y,y-x]]){const b=[a[0]+u,a[1]+v],q=N(b);if(b[0]<=0n||!b[1]||used.has(q)||!factors(q))continue;used.add(q);W.push(b);}
  }
  for(let cap of [12,32,64,128]){let w=W.slice(0,cap);if(w.length<2||rows.some(r=>r.h===h&&r.construct.n===2*w.length))continue;let construct=analyze(w),control=[0,1,2].map(mode=>analyze(w.map(([x,y],i)=>i===0||((i*(mode+2)+mode)%5)<2?[x,y]:[abs(y),x])));rows.push({h,construct,control});}
 }
 return {rows,checked,denominatorChecks};
}
console.log(JSON.stringify(replay(),null,2));
