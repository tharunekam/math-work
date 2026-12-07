// Exact cyclotomic coefficient arithmetic and univariate polynomial elimination.
// No extraction of floating-point roots and no division by unknown parameters.
export function verify(m,packet,minPrime=1024,candidate=0,extra=-1) {
 const factorsPhi=new Map();function cyclotomic(n) {
  if(factorsPhi.has(n))return factorsPhi.get(n);
  let v=Array(n+1).fill(0n);v[n]=1n;v[0]=-1n;
  for(let j=1;j<n;j++)if(n%j===0){let div=cyclotomic(j),out=Array(v.length-div.length+1).fill(0n);
   for(let i=out.length-1;i>=0;i--){out[i]=v[i+div.length-1];for(let k=0;k<div.length;k++)v[i+k]-=out[i]*div[k];}
   if(v.some(a=>a!==0n))throw Error("cyclotomic polynomial division failed");v=out;}
  factorsPhi.set(n,v);return v;
 }
 const M=cyclotomic(m),d=M.length-1,zero=Array(d).fill(0n);
 const K=(x=[])=>{let a=Array(Math.max(d,x.length)).fill(0n);x.forEach((b,i)=>a[i]=BigInt(b));for(let i=a.length-1;i>=d;i--){let b=a[i];for(let j=0;j<d;j++)a[i-d+j]-=b*M[j];}return a.slice(0,d);};
 const add=(a,b)=>a.map((x,i)=>x+b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i]),scale=(a,n)=>a.map(z=>z*BigInt(n));
 const nonzero=a=>a.some(x=>x!==0n),one=K([1]),z=K([0,1]);
 const mult=(a,b)=>{let p=Array(2*d-1).fill(0n);for(let i=0;i<d;i++)if(a[i])for(let j=0;j<d;j++)if(b[j])p[i+j]+=a[i]*b[j];return K(p);};
 const zz=[one];for(let i=1;i<m;i++)zz.push(mult(zz[i-1],z));const Z=i=>zz[(i%m+m)%m];
 const gg=(x,y)=>{x=x<0n?-x:x;y=y<0n?-y:y;while(y){let r=x%y;x=y;y=r;}return x;};
 const units=Array.from({length:m-1},(_,i)=>i+1).filter(i=>gg(BigInt(i),BigInt(m))===1n);
 const aut=(a,r)=>a.reduce((b,v,i)=>add(b,scale(Z(i*r),v)),zero),cj=a=>aut(a,m-1);
 const adj=a=>units.slice(1).reduce((p,r)=>mult(p,aut(a,r)),one);
 const trim=a=>{while(a.length&&!nonzero(a.at(-1)))a.pop();return a;};
 const cs=(a,c)=>trim(a.map(x=>mult(x,c))),ns=(a,n)=>trim(a.map(x=>scale(x,n))),plus=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]??zero,b[i]??zero)));
 const minus=(a,b)=>plus(a,ns(b,-1)), prod=(a,b)=>{if(!a.length||!b.length)return [];let o=Array.from({length:a.length+b.length-1},()=>zero);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)o[i+j]=add(o[i+j],mult(a[i],b[j]));return trim(o);};
 const shift=(p,n)=>p.length?[...Array(n).fill(zero),...p]:[];
 const norm=p=>{p=trim(p);if(!p.length)return [];if(p.length===1)return [one];const top=p.at(-1);if(top.slice(1).some(x=>x!==0n))p=cs(p,adj(top));
    if(p.at(-1).slice(1).some(x=>x!==0n))throw Error("norm did not descend");
    let gcd=p.flat().reduce(gg,0n);if(p.at(-1)[0]<0n)gcd=-gcd;return p.map(c=>c.map(x=>x/gcd));};
 const rem=(a,b)=>{a=norm(a);while(a.length>=b.length){if(b.length===1)return [];let n=a.length-b.length,aa=a.at(-1),bb=b.at(-1);a=norm(minus(cs(a,bb),shift(cs(b,aa),n)));}return a;};
 const prime=p=>{if(p<2)return false;for(let i=2;i*i<=p;i++)if(p%i===0)return false;return true;};
 const pow=(a,n,p)=>{let r=1;while(n){if(n%2)r=r*a%p;a=a*a%p;n=Math.floor(n/2);}return r;};
 let p=1+2*m;while(p<minPrime||!prime(p))p+=2*m;
 let u=2;while(u<p && (pow(u,m,p)!==1||Array.from({length:m-1},(_,i)=>i+1).some(k=>pow(u,k,p)===1)))u++;
 if(u===p)throw Error("no exact finite character");
 const primeBig=BigInt(p);const weak=new WeakMap();
 const ev=a=>{if(weak.has(a))return weak.get(a);let v=0;for(let i=a.length-1;i>=0;i--)v=(v*u+Number(a[i]%primeBig)+p)%p;weak.set(a,v);return v;};
 const mp=r=>r.map(ev),tr=r=>{while(r.length&&!r.at(-1))r.pop();return r;},inv=Array.from({length:p},(_,j)=>j?pow(j,p-2,p):0);
 const mcoprime=(A,B)=>{let a=mp(A),b=mp(B);if(!a.at(-1)||!b.at(-1))return false;
  while(b.length>1){while(a.length>=b.length){const n=a.length-b.length,x=a.at(-1)*inv[b.at(-1)]%p;for(let j=0;j<b.length;j++)a[j+n]=(a[j+n]-x*b[j]%p+p)%p;tr(a);}[a,b]=[b,a];}return b.length===1;};
 const gcd=(a,b)=>{if(a.length&&b.length&&mcoprime(a,b))return [one];a=norm(a);b=norm(b);while(b.length){const r=rem(a,b);a=b;b=r;}return a;};
 const key=p=>p.map(a=>a.join(",")).join(";");const A=sub(one,Z(-1)),B=sub(one,Z(1)),C=sub(one,Z(-2)),E=sub(one,Z(2)),D=sub(mult(A,E),mult(B,C)),D2=mult(D,D),S=[zero,D];
 if(!nonzero(D))throw Error("singular old anchors");
 const labels=[];for(let j=1;j<=Math.floor(m/2);j++)labels.push([zero,sub(sub(scale(one,2),Z(j)),Z(-j))]);for(let j=0;j<m;j++)labels.push([scale(Z(-j),-1),scale(one,2),scale(Z(j),-1)]);
 const L=labels.length,phase=Array(2*m+1).fill(zero);phase[0]=scale(one,-1);phase[2*m]=one;
 
 const modc=x=>(x%p+p)%p,ma=(a,b)=>tr(Array.from({length:Math.max(a.length,b.length)},(_,j)=>modc((a[j]??0)+(b[j]??0)))),ms=(a,n)=>tr(a.map(c=>modc(c*n))),mm=(a,b)=>{if(!a.length||!b.length)return [];let c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=modc(c[i+j]+a[i]*b[j]);return tr(c);},mminus=(a,b)=>ma(a,ms(b,-1));
 const mgcd=(a,b)=>{a=tr(a.slice());b=tr(b.slice());while(b.length){while(a.length>=b.length){const n=a.length-b.length,r=a.at(-1)*inv[b.at(-1)]%p;for(let i=0;i<b.length;i++)a[n+i]=modc(a[n+i]-r*b[i]);tr(a);}[a,b]=[b,a];}return a.length?ms(a,inv[a.at(-1)]):[];};
 const mD=ev(D),mD2=ev(D2),mL=labels.map(mp),mT=mL.map(l=>[0,...ms(l,mD2)]),mZ=zz.map(ev);
 const factors=[ [zero,one] ];let negIndices=new Set();for(let j=0;j<m;j++){factors.push([scale(Z(j),-1),one]);if(m%2)factors.push([Z(j),one]);else if(j%2)factors.push([scale(Z(j),-1),zero,one]);}
 // Here b is monic in K[w]. For every other exact gcd, use pseudo-division,
 // preserving quotient times divisor up to a nonzero scalar, then verify the remainder.
 const divideExact=(aa,b)=>{let a=aa.slice(),q=[];while(a.length>=b.length){const n=a.length-b.length,top=a.at(-1),bl=b.at(-1);q=plus(cs(q,bl),shift([top],n));a=minus(cs(a,bl),shift(cs(b,top),n));}if(a.length)throw Error("non-exact phase/vanishing-locus division");return norm(q);};
 const cutLog=[];const strip=(first,R,off)=>{cutLog.length=0;let g=norm(first);if(g.length<2)return g;
  for(const t of factors){
    if(g.length<t.length||mcoprime(g,t))continue;
    while(g.length>=t.length&&!rem(g,t).length){cutLog.push(factors.indexOf(t));g=divideExact(g,t);}
    if(g.length<2)return g;
  }
  for(const t of [R,off]){
    if(mcoprime(g,t))continue;
    for(;;){const z=gcd(g,t);if(z.length<=1)break;cutLog.push(-1);g=divideExact(g,z);if(g.length<2)return g;}
  }return g;};
 const msite=(X,Y,j,second)=>{const dz=mD*mZ[j]%p,di=mD*mZ[(m-j)%m]%p;return mm(mminus(X,second?[0,0,dz]:[0,dz]),mminus(Y,second?[di]:[0,di]));};
 const det=M=>{const n=M.length;let delta=1;
   for(let a=0;a<n;a++){
    let b=a;while(b<n&&!M[b][a])b++;
    if(b===n)return 0;
    if(a!==b){[M[a],M[b]]=[M[b],M[a]];delta=modc(-delta);}
    const lead=M[a][a];delta=delta*lead%p;
    for(let c=a+1;c<n;c++)if(M[c][a]){
      const v=M[c][a]*inv[lead]%p;
      for(let h=a;h<n;h++)M[c][h]=modc(M[c][h]-v*M[a][h]);
    }
   }return delta;
 };
 const resultant=(f,v)=>{const m=f.length-1,n=4,N=m+n;
   const matrix=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>{
      const right=i>=n,pol=right?v:f,offset=right?i-n:i;return pol[j-offset]??0;
   }));return det(matrix);};
 const canonical=p=>{let a=trim(p);return a;};
 const makeReduced=(sides)=>{let content=0n;for(const poly of sides)for(const row of poly)for(const c of row)content=gg(content,c);
   if(content>1n)for(let a=0;a<sides.length;a++)sides[a]=sides[a].map(row=>row.map(c=>c/content));
   return sides;
 };
 const bz=(a,b)=>{
   let a0=[a,[one],[]],b0=[b,[],[one]];
   while(b0[0].length){
     while(a0[0].length>=b0[0].length){
       const n=a0[0].length-b0[0].length,aa=a0[0].at(-1),bb=b0[0].at(-1);
       a0=makeReduced(a0.map((q,i)=>minus(cs(q,bb),shift(cs(b0[i],aa),n))));
     }
     [a0,b0]=[b0,a0];
   }
   if(a0[0].length!==1)throw Error("genuine common root in exact cyclotomic field");
   const [lam,U,V]=a0,identity=plus(prod(U,a),prod(V,b));
   if(key(identity)!==key(lam))throw Error("bad exact Bezout polynomial identity");
   const mu=adj(lam[0]),integer=mult(lam[0],mu);
   if(!integer[0]||integer.slice(1).some(c=>c!==0n))throw Error("Bezout constant norm is not a nonzero integer");
   return {U,V,lam:lam[0],mu,c:integer[0]};
 };
 const pack=p=>JSON.parse(JSON.stringify(p,(_,v)=>typeof v==="bigint"?v.toString():v));
 const reports=[];
 for(const row of packet){
   const [arity,j,k,prime0,siteID,degree]=row,i=m>>1;
   if(arity!==m||prime0!==p)throw Error("order / prime mismatch");
   const hJ=minus(labels[j],labels[i]),hK=minus(labels[k],labels[i]),X=minus(cs(hJ,E),cs(hK,B)),Y=minus(cs(hK,A),cs(hJ,C)),R=prod(X,Y),off=minus(R,prod(S,S));
   const anchor=[i,j,k];
   if(siteID===-3||siteID===-2){if((siteID===-3?R:off).length)throw Error("false center/unit");reports.push({anchor,siteID});continue;}
   if(siteID===-4){if(m!==6||j!==0||![5,7].includes(k))throw Error("unrecognized signed fallback");reports.push({anchor,siteID});continue;}
   const site=(t,second)=>prod(minus(X,shift([mult(D,Z(t))],second?2:1)),minus(Y,shift([mult(D,Z(-t))],second?0:1)));
   const target=labels.map(l=>shift(cs(l,D2),1));
   const original=minus(site(candidate%m,candidate>=m),target[extra<0?i:extra]), first=norm(original),g=strip(first,R,off);
   if(!first.length||!g.length)throw Error("zero first anchor under saturation");
   const h=divideExact(first,g);
   if(key(norm(prod(h,g)))!==key(first))throw Error("claimed saturated factor has incorrect characteristic-zero cofactor");
   if(h.length>1){
     let b=[one];for(const t of [[zero,one],phase,R,off])b=rem(prod(b,t),h);
     let power=[one];for(let a=0;a<h.length-1;a++)power=rem(prod(power,b),h);
     if(power.length)throw Error("claimed removed factor is not supported in the excluded phase/observer domain");
   }
   const tagged=[["zero",0]];
   for(let j=0;j<m;j++){tagged.push(["linear",j]);if(m%2)tagged.push(["negative",j]);else if(j%2)tagged.push(["square",j]);}
   const cuts=cutLog.map(q=>tagged[q]);if(cuts.some(v=>!v))throw Error("nonphase factor in this bank");
   const monicDiv=(a,b)=>{let x=a.slice(),y=Array(Math.max(0,a.length-b.length+1)).fill(zero);if(key([b.at(-1)])!==key([one]))throw Error("not monic");
     while(x.length>=b.length){const n=x.length-b.length,lead=x.at(-1);y[n]=lead;x=minus(x,shift(cs(b,lead),n));}
     if(x.length)throw Error("nonzero exact synthetic remainder");return trim(y);};
   let trueG=original;
   for(const idx of cutLog)trueG=monicDiv(trueG,factors[idx]);
   let reconstructed=trueG;for(const q of cutLog)reconstructed=prod(reconstructed,factors[q]);
   if(key(reconstructed)!==key(original))throw Error("original polynomial factorization mismatch");
   if(siteID<0){if(trueG.length!==1)throw Error("nonconstant trueG");
      const l=trueG[0],mu=adj(l),c=mult(l,mu);if(!c[0]||c.slice(1).some(x=>x!==0n))throw Error("bad constant");
      reports.push({anchor,siteID,phase:cuts,g:pack(trueG),mu:pack(mu),c:c[0].toString()});continue;}
   const queried=site(siteID%m,siteID>=m),witnesses=[];
   for(const t of target){const e=minus(queried,t);witnesses.push({...pack(bz(trueG,e)),e:pack(e)});}
   reports.push({anchor,siteID,phase:cuts,g:pack(trueG),degree,witnesses});
 }
 return {m,p,u,reports};
}
