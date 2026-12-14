function replay(rows){
 const check=(b,m)=>{if(!b)throw Error(m)},norm=(a,b)=>{let x=BigInt(a[1]-b[1]),y=BigInt(a[2]-b[2]);return ((2n*x-y)**2n+3n*y*y)/4n},abs=a=>a<0n?-a:a,gcd=(a,b)=>b?gcd(b,a%b):abs(a);
 let total=0,strict=0,strictPin=0,secants=0,checks=0,improved=0;
 let summaries=[];
 for(const r of rows){if(r.final.K<r.init.K)improved++;let p=r.ps.map(BigInt);const prod=t=>p.reduce((a,v,i)=>t>>i&1?a*v:a,1n);
  for(const mode of ["init","final"]){const o=r[mode], A=o.A,B=o.B;
   check(A.length===r.n&&B.length===r.n,"size");check(new Set([...A,...B].map(a=>a.slice(1).join(","))).size===2*r.n,"disjoint");
   for(const a of [...A,...B]){let t=0;for(let i=0;i<5;i++){let v=BigInt(a[1])+BigInt(r.roots[i])*BigInt(a[2]);if(v%p[i]===0n)t|=1<<i}check(t===a[0],"tag");check(t.toString(2).replace(/0/g,"").length===3,"weight")}
   let K=new Set(),g=0n,coverage=Array(6).fill(0),bestPin=0;
   for(const a of A){let S=new Set();for(const b of B){let l=norm(a,b);check(l>0n&&l%prod(a[0]&b[0])===0n,"distance");K.add(l);S.add(l);g=gcd(g,l);coverage[p.filter(q=>l%q===0n).length]++;total++}bestPin=Math.max(bestPin,S.size)}
   for(const b of B)bestPin=Math.max(bestPin,new Set(A.map(a=>norm(a,b))).size);
   check(K.size===o.K&&g===BigInt(o.gcd)&&coverage.join()===o.coverage.join()&&bestPin===o.bestPin,"palette");
   const rad=[...A,...B].reduce((v,a)=>{let n=norm(a,[0,0,0]);return n>v?n:v},0n);check(rad===BigInt(o.radius2)&&rad<prod(31)**2n,"radius");
   let CA=new Map(),CB=new Map();for(const [X,C] of [[A,CA],[B,CB]])for(const a of X){if(!C.has(a[0]))C.set(a[0],[]);C.get(a[0]).push(a)}
   const diam=X=>X.reduce((m,a)=>X.reduce((m,b)=>{let l=norm(a,b);return l>m?l:m},m),0n);
   function cap(X,Y){let d=diam(X),step=prod(X[0][0])*prod(X[0][0]&~Y[0][0]);if(d<step)return 1;let k=1;while(k<X.length&&BigInt(k+1)**2n*step<=16n*d)k++;return k}
   let cons=new Map(),basic=0;
   for(const [t,X] of CA)for(const [s,Y] of CB){
    let lo=null,hi=0n,lb=Math.max(Math.ceil(X.length/cap(X,Y)),Math.ceil(Y.length/cap(Y,X))),actual=new Set();
    for(const [U,V] of [[X,Y],[Y,X]])for(const a of U){let fibers=new Map();for(const b of V){let l=norm(a,b);if(!fibers.has(l))fibers.set(l,[]);fibers.get(l).push(b);actual.add(l);if(lo===null||l<lo)lo=l;if(l>hi)hi=l}
     for(const F of fibers.values()){check(F.length<=cap(V,U),"fiber");for(let j=0;j<F.length;j++)for(let k=0;k<j;k++){let q=norm(F[j],F[k]);check(q%(prod(V[0][0])*prod(V[0][0]&~U[0][0]))===0n,"secant");secants++}}
    }
    check(lb<=actual.size,"lb");basic=Math.max(basic,lb);cons.set(`${t},${s}`,{d:prod(t&s),lo,hi,lb,actual});
   }
   let chosen=o.chosen.map(c=>cons.get(c.join(","))),bound=0;
   for(let i=0;i<chosen.length;i++){let c=chosen[i];bound+=c.lb;for(let j=0;j<i;j++){let a=chosen[j],l=a.d/gcd(a.d,c.d)*c.d,lo=a.lo>c.lo?a.lo:c.lo,hi=a.hi<c.hi?a.hi:c.hi;let count=hi<lo?0n:hi/l-(lo-1n)/l;let ca=a.hi/a.d-(a.lo-1n)/a.d,cc=c.hi/c.d-(c.lo-1n)/c.d;let min=[count,ca,cc].reduce((a,b)=>a<b?a:b);let actual=[...a.actual].filter(v=>c.actual.has(v)).length;check(BigInt(actual)<=min,"intersection");bound-=Number(min);checks++}}
   check(bound===o.arithmeticBound&&bound<=K.size&&basic===o.basic,"certificate");if(bound>basic)strict++;if(bound>bestPin)strictPin++;
   summaries.push({ps:r.ps,n:r.n,mode,K:K.size,bound,bestPin,basic,chosen:o.chosen.length});
  }
 }
 return {configurations:summaries.length,total,strict,strictPin,secants,checks,improved,summaries};
}
console.log(JSON.stringify(replay(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
