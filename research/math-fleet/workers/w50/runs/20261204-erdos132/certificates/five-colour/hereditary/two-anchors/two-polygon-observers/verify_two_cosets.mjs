// Exact cyclotomic coefficient arithmetic and univariate polynomial elimination.
// No extraction of floating-point roots and no division by unknown parameters.
export function verify(m) {
 const cycl={3:[1,1,1],4:[1,0,1],5:[1,1,1,1,1],6:[1,-1,1],7:[1,1,1,1,1,1,1],8:[1,0,0,0,1],9:[1,0,0,1,0,0,1],10:[1,-1,1,-1,1],11:Array(11).fill(1),12:[1,0,-1,0,1],13:Array(13).fill(1),14:[1,-1,1,-1,1,-1,1]};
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
 const gcd=(a,b)=>{a=norm(a);b=norm(b);while(b.length){const r=rem(a,b);a=b;b=r;}return a;};
 const key=p=>p.map(a=>a.join(",")).join(";");const A=sub(one,Z(-1)),B=sub(one,Z(1)),C=sub(one,Z(-2)),E=sub(one,Z(2)),D=sub(mult(A,E),mult(B,C)),D2=mult(D,D),S=[zero,D];
 if(!nonzero(D))throw Error("singular old anchors");
 const labels=[];for(let j=1;j<=Math.floor(m/2);j++)labels.push([zero,sub(sub(scale(one,2),Z(j)),Z(-j))]);for(let j=0;j<m;j++)labels.push([scale(Z(-j),-1),scale(one,2),scale(Z(j),-1)]);
 const L=labels.length,phase=Array(2*m+1).fill(zero);phase[0]=scale(one,-1);phase[2*m]=one;
 const records=[],examples=[],table={};let branches=0,excluded=0,identities=0,post=0;
 for(let i=0;i<L;i++)for(let j=0;j<L;j++)for(let k=0;k<L;k++){
   branches++;const hJ=minus(labels[j],labels[i]),hK=minus(labels[k],labels[i]),X=minus(cs(hJ,E),cs(hK,B)),Y=minus(cs(hK,A),cs(hJ,C)),R=prod(X,Y),off=minus(R,prod(S,S));
   if(!R.length||!off.length){identities++;continue;}
   let keep=new Map();
   const site=(t,second)=>prod(minus(X,shift([mult(D,Z(t))],second?2:1)),minus(Y,shift([mult(D,Z(-t))],second?0:1)));
   const target=labels.map(l=>shift(cs(l,D2),1));const first=gcd(minus(site(0,false),target[i]),[]);if(first.length===1)continue;keep.set(key(first),first);
   for(const [n,s] of [...Array.from({length:m-3},(_,v)=>[v+3,false]),...Array.from({length:m},(_,v)=>[v,true])]){
    if(!keep.size)break;const value=site(n,s),tests=target.map(l=>minus(value,l));const next=new Map();
    if(tests.some(t=>!t.length))continue;
    for(const r of keep.values())for(const t of tests){const v=gcd(r,t);if(v.length!==1)next.set(key(v),v);}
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
 return {m,old_labels:L,normalized_assignments:branches,identically_center_or_on_circle:identities,
   reciprocal_factors_before_saturation:post,entirely_excluded_factors:excluded,exceptional:records};
}

if(typeof process!=="undefined"&&process.argv[1]?.endsWith("verify_two_cosets.mjs"))console.log(JSON.stringify(verify(Number(process.argv[2])),null,2));
