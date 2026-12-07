function cfField(p){
 const m=x=>(x%p+p)%p,tr=a=>{while(a.length&&!a.at(-1))a.pop();return a},sc=(a,t)=>tr(a.map(x=>m(x*t))),ad=(a,b)=>tr(Array.from({length:Math.max(a.length,b.length)},(_,i)=>m((a[i]||0)+(b[i]||0)))),su=(a,b)=>ad(a,sc(b,-1)),mu=(a,b)=>{if(!a.length||!b.length)return[];let q=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)q[i+j]+=a[i]*b[j];return tr(q.map(m))},iv=Array(p).fill(0);iv[1]=1;for(let a=2;a<p;a++)iv[a]=m(-Math.floor(p/a)*iv[p%a]);
 const dv=(a,b)=>{if(!b.length)throw Error('zero polynomial divisor');a=a.slice();let q=Array(Math.max(0,a.length-b.length+1)).fill(0),z=iv[b.at(-1)];while(a.length>=b.length){let j=a.length-b.length,x=a.at(-1)*z%p;q[j]=x;for(let i=0;i<b.length;i++)a[i+j]=m(a[i+j]-x*b[i]);tr(a)}return[q,a]};
 const mon=a=>a.length?sc(a,iv[a.at(-1)]):[],gd=(a,b)=>{while(b.length)[a,b]=[b,dv(a,b)[1]];return mon(a)},ones=new Map;function all(d){if(!ones.has(d)){let z=[];for(let i=0;i<p**d;i++){let a=[],r=i;for(let j=0;j<d;j++){a.push(r%p);r=Math.floor(r/p)}z.push([...a,1])}ones.set(d,z)}return ones.get(d)}
 const dif=a=>tr(a.slice(1).map((x,i)=>x*(i+1)%p));function sqf(a){if(a.length<2)return[1];let g=gd(a,dif(a)),w=dv(a,g)[0],r=[1];for(let k=1;w.length>1;k++){let y=gd(w,g);if(k%2)r=mu(r,dv(w,y)[0]);w=y;g=dv(g,y)[0]}if(g.length>1)r=mu(r,sqf(g.filter((_,i)=>i%p===0)));return mon(r)}
 function factorSmall(f){f=mon(f);let out=[];for(let d=1;2*d<=f.length-1;d++)for(let a of all(d)){let [q,r]=dv(f,a);if(r.length)continue;out.push(a);f=q;if(2*d>f.length-1)break}if(f.length>1)out.push(f);return out}
 function factors(f){let rest=mon(f),out=[];for(let a of factorSmall(sqf(rest))){let e=0,q;while(!(q=dv(rest,a))[1].length){rest=q[0];e++}out.push([a,e])}return out}
 function divs(fs){const arr=[[1]];for(let f of fs)arr.push(...arr.map(a=>mu(a,f)));return arr}
 function rootPart(f,lead){const d=(f.length-1)/2;if(d!==Math.floor(d)||lead*lead%p!==f.at(-1))throw Error('wrong square root degree');let s=Array(d+1).fill(0);s[d]=lead;for(let j=1;j<=d;j++){let c=f[2*d-j]||0;for(let i=1;i<j;i++)c-=s[d-i]*s[d-j+i];s[d-j]=m(c*iv[2*lead%p])}return s}
 const prod=(a,k,f)=>{let r=[1];for(;k;k=Math.floor(k/2)){if(k%2)r=dv(mu(r,a),f)[1];if(k>=2)a=dv(mu(a,a),f)[1]}return r};
 return{p,m,tr,sc,ad,su,mu,iv,dv,mon,gd,all,dif,sqf,factorSmall,divs,rootPart,prod}
}

function candidateStream(p,max,field,d1,d2,acc){
 const {m,tr,sc,ad,su,mu,iv,dv,mon,gd,all,dif,sqf,factorSmall,divs,rootPart,prod}=field;const D=[8,10,-1].map(m),G=[-40,-2,5].map(m),F=[64,0,76,0,1].map(m),N=mu(D,su(G,D)),d3=mu(mu(D,D),D),g1=d1.length-1,g2=d2.length-1,c=3-(g1+g2)/2;if(!Number.isInteger(c))return;
 const qt=sc(d2,5),gd1=mu(G,d1),disc=mu(qt,gd1),s=rootPart(disc,5%p),scaleAllowed=k=>k>=3&&k<=max;let P=[],Q=qt,um=[1],u=[],vm=[],v=[1];const stored=new Set;
 function test(U,V){if(!U.length||U.at(-1)!==1)return;let M=g1+2*(U.length-1);if(!scaleAllowed(M)||g2+2*(V.length-1)!==M+2)return;
   const A1=mu(d1,mu(U,U)),a0=su(mu(G,A1),mu(qt,mu(V,V)));if(a0.length!==N.length)return;let b=a0.at(-1)*iv[N.at(-1)]%p;if(!N.every((z,i)=>m(z*b)===a0[i]))return;acc.norm++;
   const a=iv[b],A=su(sc(A1,a),D),f3=ad(d3,mu(F,A)),delta=sqf(mu(mu(d1,d2),f3));if(delta.length-1+M%2<=2){let id=A.join(',');if(!stored.has(id)){acc.good.push({A,degree:M});stored.add(id)}}}
 for(let iter=0;iter<max+16;iter++){let a=dv(ad(P,s),Q)[0],uid=ad(mu(a,u),um),vid=ad(mu(a,v),vm);um=u;u=uid;vm=v;v=vid;let deg=u.length-1;if(g1+2*deg>max)break;
  P=su(mu(a,Q),P);const z=dv(su(disc,mu(P,P)),Q);if(z[1].length)throw Error('CF quotient');Q=z[0];let nd=Infinity;if(Q.length){let ai=dv(ad(P,s),Q)[0];nd=deg+ai.length-1;if(nd<=deg)throw Error('CF degrees')};
  let coeff=iv[u.at(-1)];test(sc(u,coeff),sc(v,coeff));if(c>=0)for(let j=0;j<=c&&deg+j<nd&&g1+2*(deg+j)<=max;j++){
    let bound=c-j;for(let b0 of all(bound+1)){let B=tr(b0.slice(0,-1));if(!B.length)continue;for(let a0 of all(j)){let A=su(sc(a0,coeff),dv(mu(B,um),u)[0]),U=ad(mu(A,u),mu(B,um)),V=ad(mu(A,v),mu(B,vm));test(U,V)}}}
  if(!Q.length)break;
 }
}

function coverPolynomials(p,max,even=null){
 const field=cfField(p),{m,tr,sc,ad,su,mu,iv,dv,mon,gd,all,dif,sqf,factorSmall,divs,rootPart,prod}=field,D=[8,10,-1].map(m),G=[-40,-2,5].map(m),F=[64,0,76,0,1].map(m),S1=mu(mu(D,su(D,G)),su(mu(D,D),F)),S2=mu(mu(D,su(D,G)),su(mu(D,G),F)),N=mu(D,su(G,D)),fixed=new Set;
 const rad=f=>dv(f,gd(f,dif(f)))[0],p1=factorSmall(rad(S1)),p2=factorSmall(rad(S2)),nfs=factorSmall(rad(N)),gfs=factorSmall(rad(G)),allfs=[...p1,...p2,...gfs],free=all(1).concat(all(2).filter(z=>!gd(z,dif(z)).slice(1).length)),odd=f=>f.length%2===0,squares=new Set(Array.from({length:p},(_,i)=>i*i%p));
 const candidates=(support,maxfree)=>{let fields=[];for(let a of divs(support))for(let b of [[1],...free]){if(b.length>maxfree+1||gd(b,support.reduce(mu,[1])).length>1)continue;let c=mu(a,b);fields.push({c,extra:b,fs:factorSmall(c)});}return fields;};
 const u1=candidates(p1,2),u2=candidates(p2,2),acc={p,max,raw:0,allowed:0,norm:0,good:[]};
 const cache=new Map;function chr(f,l){const z=f.join(',')+'/'+l.join(',');if(!cache.has(z)){const a=dv(f,l)[1];let c=0;if(a.length){const u=prod(a,(p**(l.length-1)-1)/2,l);if(u.length!==1)throw Error('character');c=u[0]===1?1:-1;}cache.set(z,c)}return cache.get(z)}
 for(const u of u1)for(const v of u2){let d1=u.c,d2=v.c;if(odd(d1)!==odd(d2)||(even!==null&&odd(d1)===even)|| (u.extra.length-1)+(v.extra.length-1)>2-(odd(d1)?1:0))continue;acc.raw++;
  const dcommon=gd(d1,d2);if(dv(N,dcommon)[1].length)continue;const A=mu(G,d1),B=sc(d2,5);
  let allowed=[1,-1];for(let l of [...nfs,...u.fs,...v.fs,...gfs]){const a=chr(A,l),b=chr(B,l),nn=chr(N,l),minus1=odd(l)&&!squares.has(p-1)?-1:1;
   if(!nn){if(a&&b&&a*b===-1){allowed=[];break}continue}if(!a&&!b){allowed=[];break}
   if(!a||!b){let need=(a||minus1*b)*nn;allowed=allowed.filter(k=>(odd(l)?k:1)===need);if(!allowed.length)break}}
  if(!allowed.length)continue;acc.allowed++;candidateStream(p,max,field,d1,d2,acc);}
 return acc;
}

export {cfField,coverPolynomials};

