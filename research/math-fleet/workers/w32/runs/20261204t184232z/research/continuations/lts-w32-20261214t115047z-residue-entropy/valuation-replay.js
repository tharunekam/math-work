function replay(input){
 const norm=([x,y])=>((2*x-y)**2+3*y*y)/4,sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u-y*v],conj=([x,y])=>[x-y,-y],mod=(x,p)=>(x%p+p)%p,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),id=z=>z.join(",");
 const val=(a,p)=>{let e=0;if(a<=0)throw Error("valuation zero");while(a%p===0){a/=p;e++}return e},factors=a=>{let out=[];for(let p=2;p*p<=a;p++)if(a%p===0){let e=val(a,p);out.push([p,e]);a/=p**e}if(a>1)out.push([a,1]);return out};
 let primeCache=new Map;
 function gen(p){if(primeCache.has(p))return primeCache.get(p);let h=Math.ceil(2*Math.sqrt(p/3));for(let x=-h;x<=h;x++)for(let y=-h;y<=h;y++)if(norm([x,y])===p){let a=[x,y];primeCache.set(p,a);return a}throw Error("not split")}
 function vp(z,p,pi){let e=0;while(true){let w=mul(z,conj(pi));if(w.some(x=>x%p!==0))return e;z=w.map(x=>x/p);e++;if(e>50)throw Error("zero")}}
 const choose=k=>k*(k-1)/2,bucket=(k,r)=>{let s=Math.floor(k/r),e=k%r;return r*s*(s-1)/2+e*s},pow=(p,e)=>BigInt(p)**BigInt(e);
 let stats={cases:0,edges:0,pins:0,labels:0,nontrivialFibers:0,secants:0,exactSplitValuationChecks:0,cutIdentityChecks:0,universalProductChecks:0,selectedLocalChecks:0,candidateChecks:0,strictNewVsOld:0,strictOldVsNew:0,oldNotExcludedThroughLimit:0,newNotExcludedThroughLimit:0,maxFiber:0,maxOldNewGain:0},rows=[],witness=null;
 for(let row of input.rows){
  const {A,B,n,ps,qs,sets,roots,P}=row,W=A.concat(B),R2=Math.max(...W.map(norm)),palette=new Set;
  if(A.length!==n||B.length!==n||new Set(W.map(id)).size!==2*n||R2!==row.actualR2||4*R2>=P)throw Error("shape");
  let local=ps.map((p,i)=>{let S=new Uint8Array(p),T=new Uint8Array(p),iv=new Int32Array(p);for(let a of sets[i][0])S[a]=1;for(let a of sets[i][1])T[a]=1;if(S.reduce((a,b)=>a+b)!==qs[i]||T.reduce((a,b)=>a+b)!==qs[i])throw Error("width");for(let a=1;a<p;a++)for(let b=1;b<p;b++)if(a*b%p===1){iv[a]=b;break}let [r,s]=roots[i];if(mod(r*r+r+1,p)||mod(s*s+s+1,p)||r===s)throw Error("roots");if(W.some(([x,y])=>S[mod(x+r*y,p)]===T[mod(x+s*y,p)]))throw Error("eligibility");return {p,S,T,iv,r,s}});
  let before={...stats};
  for(let a of A)for(let b of B)palette.add(norm(sub(a,b)));
  if(JSON.stringify([...palette].sort((a,b)=>a-b))!==JSON.stringify(row.palette)||palette.size!==row.K||[...palette].reduce(gcd,0)!==1||ps.some(p=>![...palette].some(l=>l%p===0)))throw Error("palette");
  stats.edges+=n*n;stats.cases++;
  for(let [pins,targets] of [[A,B],[B,A]])for(let a of pins){
   stats.pins++;let fibers=new Map;for(let b of targets){let z=sub(b,a),L=norm(z);if(!fibers.has(L))fibers.set(L,[]);fibers.get(L).push(z)}
   const alocal=local.map(o=>[mod(a[0]+o.r*a[1],o.p),mod(a[0]+o.s*a[1],o.p)]);
   for(let [L,zs] of fibers){stats.labels++;let k=zs.length;stats.maxFiber=Math.max(stats.maxFiber,k);let C=choose(k),fac=factors(L),I=1,Bs=1;
    for(let [p,s] of fac){if(p%3===1)Bs*=p**s;else I*=p**s}if(I*Bs!==L)throw Error("factor");
    let rp=local.map((o,i)=>{let {p,S,T,iv}=o;if(L%p===0)return 0;let [u0,v0]=alocal[i],r=0;for(let u=0;u<p;u++){let d=mod(u-u0,p);if(!d)continue;let v=mod(v0+(L%p)*iv[d],p);if(S[u]!==T[v])r++}if(r<1||r>2*qs[i])throw Error("local count");stats.selectedLocalChecks++;return r});
    if(k>=2){
     stats.nontrivialFibers++;let V=1n;for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){let d=norm(sub(zs[i],zs[j]));if(!d)throw Error("secant");V*=BigInt(d);stats.secants++}
     for(let [p,s] of fac.filter(([p,s])=>p%3===1).concat(ps.filter(p=>L%p!==0).map(p=>[p,0]))){
      const pi=gen(p),es=zs.map(z=>vp(z,p,pi));for(let e of es)if(e>s)throw Error("e");let spread=0,cut=0;
      for(let i=0;i<k;i++)for(let j=i+1;j<k;j++){
       let d=sub(zs[i],zs[j]),v=vp(d,p,pi),actual=val(norm(d),p),e=es[i],f=es[j];if(actual!==s-e-f+2*v||e!==f&&actual!==s-Math.abs(e-f)||e===f&&(actual<s||(actual-s)%2))throw Error("valuation identity");spread+=Math.abs(e-f);stats.exactSplitValuationChecks++;
      }
      for(let t=1;t<=s;t++){let h=es.filter(e=>e>=t).length;cut+=h*(k-h)}
      if(spread!==cut||cut>s*Math.floor(k*k/4))throw Error("cut");stats.cutIdentityChecks++;
     }
     let D=pow(I,C)*pow(Bs,bucket(k,2));for(let i=0;i<ps.length;i++)if(rp[i])D*=pow(ps[i],2*bucket(k,rp[i]));
     if(V%D!==0n||V>pow(k,k)*pow(L,C))throw Error("universal");stats.universalProductChecks++;
    }
    let lim=Math.min(n,12),oldCap=lim+1,newCap=lim+1;
    for(let t=2;t<=lim;t++){
     let c=choose(t),oldD=1n,newD=1n;
     for(let i=0;i<ps.length;i++){let p=ps[i];if(rp[i]){let d=pow(p,2*bucket(t,rp[i]));newD*=d;oldD*=d}else oldD*=pow(p,qs[i]===1?c:bucket(t,2))}
     let oldUpper=pow(t,t)*pow(L,c),newUpper=pow(t,t)*pow(Bs,Math.floor(t*t/4));
     if(oldD>oldUpper&&oldCap===lim+1)oldCap=t;
     if(newD>newUpper&&newCap===lim+1)newCap=t;
     if((oldCap<=k)||(newCap<=k))throw Error("actual fiber excluded");stats.candidateChecks++;
     if(oldCap<=lim&&newCap<=lim)break;
    }
    if(oldCap===lim+1)stats.oldNotExcludedThroughLimit++;if(newCap===lim+1)stats.newNotExcludedThroughLimit++;
    if(newCap<oldCap){stats.strictNewVsOld++;let gain=oldCap-newCap;if(gain>stats.maxOldNewGain||witness===null){stats.maxOldNewGain=gain;witness={si:row.si,n,pin:a,L,I,Bs,actualFiber:k,rp,ps,qs,oldFirstExcluded:oldCap>lim?null:oldCap,newFirstExcluded:newCap,testLimit:lim,targets:zs.map(z=>[z[0]+a[0],z[1]+a[1]])}}}
    if(oldCap<newCap)stats.strictOldVsNew++;
   }
  }
  rows.push({si:row.si,n,K:row.K,previousK:row.previousK,R2,edges:stats.edges-before.edges,labels:stats.labels-before.labels,strictNewVsOld:stats.strictNewVsOld-before.strictNewVsOld,strictOldVsNew:stats.strictOldVsNew-before.strictOldVsNew});
 }
 return {classification:"RESEARCH_ONLY",comparison:"first excluded t up to min(n,12); null/sentinel is not a bound",stats,rows,witness};
}
console.log(JSON.stringify(replay(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));
