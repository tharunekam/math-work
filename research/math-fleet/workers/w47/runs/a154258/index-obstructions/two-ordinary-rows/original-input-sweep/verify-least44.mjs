function originalCompositeCertificate(input) {
 const {n:ns,s:S,t:T,p:ps}=input,n=BigInt(ns),p=BigInt(ps),F=[0n,1n];
 while(F.at(-1)**2n<n||F.length<=S+1)F.push(F.at(-1)+F.at(-2));const q=[];
 for(let d=2;d<=4200;d++)if(!q.some(z=>z*z<=d&&d%z===0))q.push(d);
 function pow(a,d,n){let v=1n;while(d>0n){if(d&1n)v=v*a%n;a=a*a%n;d>>=1n}return v}
 const prior=[],stats={small_divisor:0,fermat_witness:0};for(let s=2;s<S;s++)for(let t=2;t<F.length;t++){const h=F[s]+F[t]**2n,r=n-h;if(r<=2n||!(r&1n)||!((F[s]|F[t])&1n))continue;
  const div=q.find(d=>BigInt(d)<r&&r%BigInt(d)===0n);if(div!==undefined){prior.push([s,t,"divisor",div]);stats.small_divisor++;continue}
  let a=2n;while(a<100n&&pow(a,r-1n,r)===1n)a++;if(a===100n)throw Error("unresolved earlier "+[s,t,r]);prior.push([s,t,"fermat",Number(a)]);stats.fermat_witness++;
 }if(p+F[S]+F[T]**2n!==n)throw Error("witness identity");const positive=F.findIndex((h,t)=>t>=2&&h*h>=n);return {n:ns,s:S,t:T,p:ps,first_impossible_square_index:positive,earlier:prior,stats};
}
function verifyMixed(nodes){const proven=new Set(),order=[];function assure(x){if(!x)throw Error("invalid certificate")};function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}
for(const [nstr,side,aval,qs]of nodes.slice().reverse()){const n=BigInt(nstr),a=BigInt(aval),q=qs.map(BigInt),e=n+BigInt(side);for(const p of q)if(!proven.has(String(p))){assure(p<1000000000000n&&p>=2n);for(let j=2n;j*j<=p;j++)assure(p%j!==0n);proven.add(String(p))}const F=q.reduce((a,b)=>a*b,1n);assure(new Set(qs).size===q.length&&e%F===0n&&(side===-1?F*F>n:(F-1n)*(F-1n)>n));function mod(x){return (x%n+n)%n}if(side===-1){function pow(b,k){let r=1n;while(k){if(k&1n)r=r*b%n;b=b*b%n;k>>=1n}return r}assure(pow(a,e)===1n);for(const p of q)assure(gcd(pow(a,e/p)-1n,n)===1n)}else{function mul([x,y],[v,w]){return [mod(x*v-y*w),mod(x*w+y*v+a*y*w)]}function pow(k){let r=[1n,0n],b=[0n,1n];while(k){if(k&1n)r=mul(r,b);b=mul(b,b);k>>=1n}return r}const [x,y]=pow(e);assure(x===1n&&y===0n);for(const p of q){const [v,w]=pow(e/p),b=v-1n;assure(gcd(b*b+a*b*w+w*w,n)===1n)}assure(gcd(a*a-4n,n)===1n)}proven.add(nstr);order.push(nstr)}return order}
const fs = await import('node:fs');
const bits = JSON.parse(fs.readFileSync(new URL('least44-earlier.json',import.meta.url),'utf8'));
const certs = JSON.parse(fs.readFileSync(new URL('least44-prime-certificates.json',import.meta.url),'utf8'));
for (const [i,p] of bits.entries()){
 const c=originalCompositeCertificate(p);
 if(JSON.stringify(c)!==JSON.stringify(p))throw Error('inconsistent composite table');
 const pack=certs.find(g=>g[0][0]===p.p);
 if(pack)verifyMixed(pack);
 console.log(JSON.stringify({input:i,n:p.n,lower:p.s,winner:p.p,certified:!!pack,earlier:p.earlier.length}));
}
