// Exact cyclotomic coefficient arithmetic and univariate polynomial elimination.
// No extraction of floating-point roots and no division by unknown parameters.
export function verify(m,firstStart=0,firstEnd=Infinity) {
 const cycl={3:[1,1,1],4:[1,0,1],5:[1,1,1,1,1],6:[1,-1,1],7:[1,1,1,1,1,1,1],8:[1,0,0,0,1],9:[1,0,0,1,0,0,1],10:[1,-1,1,-1,1],11:Array(11).fill(1),12:[1,0,-1,0,1],13:Array(13).fill(1),14:[1,-1,1,-1,1,-1,1],30:[1,1,0,-1,-1,-1,0,1,1],15:[1,-1,0,1,-1,1,0,-1,1],16:[1,0,0,0,0,0,0,0,1],17:Array(17).fill(1),18:[1,0,0,-1,0,0,1],19:Array(19).fill(1),20:[1,0,-1,0,1,0,-1,0,1],21:[1,-1,0,1,-1,0,1,0,-1,1,0,-1,1],22:Array.from({length:11},(_,i)=>i%2?-1:1),23:Array(23).fill(1),24:[1,0,0,0,-1,0,0,0,1]};
 const M=cycl[m].map(BigInt),d=M.length-1,zero=Array(d).fill(0n);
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
 let p=1+2*m;while(p<1024||!prime(p))p+=2*m;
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
 const skip=new Set([key([zero,one])]);for(let i=0;i<m;i++){skip.add(key([scale(Z(i),-1),one]));skip.add(key([Z(i),one]));skip.add(key([scale(Z(i),-1),zero,one]));}
 const modc=x=>(x%p+p)%p,ma=(a,b)=>tr(Array.from({length:Math.max(a.length,b.length)},(_,j)=>modc((a[j]??0)+(b[j]??0)))),ms=(a,n)=>tr(a.map(c=>modc(c*n))),mm=(a,b)=>{if(!a.length||!b.length)return [];let c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=modc(c[i+j]+a[i]*b[j]);return tr(c);},mminus=(a,b)=>ma(a,ms(b,-1));
 const mgcd=(a,b)=>{a=tr(a.slice());b=tr(b.slice());while(b.length){while(a.length>=b.length){const n=a.length-b.length,r=a.at(-1)*inv[b.at(-1)]%p;for(let i=0;i<b.length;i++)a[n+i]=modc(a[n+i]-r*b[i]);tr(a);}[a,b]=[b,a];}return a.length?ms(a,inv[a.at(-1)]):[];};
 const mD=ev(D),mD2=ev(D2),mL=labels.map(mp),mT=mL.map(l=>[0,...ms(l,mD2)]),mZ=zz.map(ev);
 const factors=[ [zero,one] ];let negIndices=new Set();for(let j=0;j<m;j++){factors.push([scale(Z(j),-1),one]);if(m%2)factors.push([Z(j),one]);else if(j%2)factors.push([scale(Z(j),-1),zero,one]);}
 // Here b is monic in K[w]. For every other exact gcd, use pseudo-division,
 // preserving quotient times divisor up to a nonzero scalar, then verify the remainder.
 const divideExact=(aa,b)=>{let a=aa.slice(),q=[];while(a.length>=b.length){const n=a.length-b.length,top=a.at(-1),bl=b.at(-1);q=plus(cs(q,bl),shift([top],n));a=minus(cs(a,bl),shift(cs(b,top),n));}if(a.length)throw Error("non-exact phase/vanishing-locus division");return norm(q);};
 const strip=(first,R,off)=>{let g=norm(first);if(g.length<2)return g;
  for(const t of factors){
    if(g.length<t.length||mcoprime(g,t))continue;
    while(g.length>=t.length&&!rem(g,t).length){g=divideExact(g,t);}
    if(g.length<2)return g;
  }
  for(const t of [R,off]){
    if(mcoprime(g,t))continue;
    for(;;){const z=gcd(g,t);if(z.length<=1)break;g=divideExact(g,z);if(g.length<2)return g;}
  }return g;};
 const msite=(X,Y,j,second)=>{const dz=mD*mZ[j]%p,di=mD*mZ[(m-j)%m]%p;return mm(mminus(X,second?[0,0,dz]:[0,dz]),mminus(Y,second?[di]:[0,di]));};
 let fastCount=0,needsExact=0;
 const records=[],examples=[],table={};let branches=0,excluded=0,identities=0,post=0;
 for(let i=firstStart;i<Math.min(firstEnd,L);i++)for(let j=0;j<L;j++)for(let k=0;k<L;k++){
   branches++;const hJ=minus(labels[j],labels[i]),hK=minus(labels[k],labels[i]),X=minus(cs(hJ,E),cs(hK,B)),Y=minus(cs(hK,A),cs(hJ,C)),R=prod(X,Y),off=minus(R,prod(S,S));
   if(!R.length||!off.length){identities++;continue;}
   let keep=new Map();
   const site=(t,second)=>prod(minus(X,shift([mult(D,Z(t))],second?2:1)),minus(Y,shift([mult(D,Z(-t))],second?0:1)));
   const target=labels.map(l=>shift(cs(l,D2),1));const first=gcd(minus(site(0,false),target[i]),[]);if(first.length===1)continue;
   const surviving=strip(first,R,off);
   if(surviving.length===1){fastCount++;continue;}
   const mFirst=tr(mp(surviving));if(mFirst.length>1&&mFirst.length===surviving.length) {
     const mx=mp(X),my=mp(Y);
     let pending=new Map([[mFirst.join(),mFirst]]);
     for(const [n,s] of [...Array.from({length:m-3},(_,v)=>[v+3,false]),...Array.from({length:m},(_,v)=>[v,true])]){
       if(!pending.size)break;const sp=msite(mx,my,n,s),eq=mT.map(l=>mminus(sp,l));if(eq.some(v=>!v.length))continue;
       const next=new Map();for(const g of pending.values())for(const t of eq){const v=mgcd(g,t);if(v.length>1)next.set(v.join(),v);}pending=next;
     }
     if(!pending.size){fastCount++;continue;}
   }
   needsExact++;keep.set(key(surviving),surviving);
   for(const [n,s] of [...Array.from({length:m-3},(_,v)=>[v+3,false]),...Array.from({length:m},(_,v)=>[v,true])]){
    if(!keep.size)break;const value=site(n,s),tests=target.map(l=>minus(value,l));const next=new Map();
    if(tests.some(t=>!t.length))continue;
    for(const r of keep.values())for(const t of tests){const v=gcd(r,t);if(v.length!==1&&!skip.has(key(v)))next.set(key(v),v);}
    keep=next;
   }
   for(const raw of keep.values()){
     if(!raw.length){records.push({triple:[i,j,k],universal:true});continue;}
     const g=gcd(raw,[...raw].reverse().map(cj));if(g.length<2)continue;post++;
     // Every root of g is excluded if g divides (a*(a^(2m)-1)*R*off)^degree(g).
     let block=[one];for(const b of [[zero,one],phase,R,off])block=rem(prod(block,b),g);
     let repeated=[one];for(let n=0;n<g.length-1;n++)repeated=rem(prod(repeated,block),g);
     if(!repeated.length){excluded++;continue;}
     records.push({triple:[i,j,k],g:key(g),x:key(X),y:key(Y),denominator:key(S)});
   }
 }
 return {m,exact_saturation_and_resultant:fastCount,full_cyclotomic_branches:needsExact,modular_coprimality_prime:p,primitive_character:u,old_labels:L,normalized_assignments:branches,identically_center_or_on_circle:identities,
   reciprocal_factors_before_saturation:post,entirely_excluded_factors:excluded,exceptional:records};
}
