function experiment(){
  const abs=x=>x<0n?-x:x, mod=(x,m)=>(x%m+m)%m, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
  const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], sub=(a,b)=>[a[0]-b[0],a[1]-b[1]], mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]], conj=a=>[a[0],-a[1]], scale=(a,k)=>[a[0]*k,a[1]*k], norm=a=>a[0]**2n+a[1]**2n;
  const key=a=>a.join(","), zero=a=>a[0]===0n&&a[1]===0n, near=(x,m)=>{let a=mod(x,m);return a*2n>m?a-m:a}, inv=(x,m)=>{let a=mod(x,m),b=m,u=1n,v=0n;while(b){let q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v]}if(a!==1n)throw Error("nonunit");return mod(u,m)};
  function assert(x,msg){if(!x)throw Error(msg)}
  function gpow(a,k){let b=[1n,0n];for(let i=0;i<k;i++)b=mul(a,b);return b}
  function splitPrime(p){for(let a=1n;a*a<p;a++)for(let b=1n;a*a+b*b<=p;b++)if(a*a+b*b===p)return[a,b];throw Error("not split")}
  function ggcd(a,b){while(!zero(b)){let q=mul(a,conj(b)),d=norm(b);let t=q.map(z=>(z-near(z,d))/d);[a,b]=[b,sub(a,mul(t,b))]}return a}
  function setup(spec){let ps=spec.map(([p,k])=>{p=BigInt(p);let g=gpow(splitPrime(p),k),m=p**BigInt(k),i=mod(-g[0]*inv(g[1],m),m);assert(mod(i*i+1n,m)===0n,"root");return {p,k,m,g,i}});let M=ps.reduce((a,o)=>a*o.m,1n);for(let o of ps)o.w=M/o.m;return{ps,M}}
  function tagset(ps,pts){return pts.map(a=>ps.map(o=>mod(a[0]+o.i*a[1],o.m).toString()).join(":"))}
  let state=933217n; function rand(m){state=mod(48271n*state,2147483647n);return state%m}
  function corners(spec,kind){
    let {ps,M}=setup(spec),A=[],B=[],s=ps.length,n=1<<s;
    let ga=ps.map(o=>{let x;do{x=1n+rand(o.m-1n)}while(gcd(x,o.p)!==1n);return x});
    let gb=ps.map(o=>{let x;do{x=1n+rand(o.m-1n)}while(gcd(x,o.p)!==1n);return x});
    for(let t=0;t<n;t++){let a=[0n,0n],b=[0n,0n];
      for(let j=0;j<s;j++){let o=ps[j],sgn=(t>>j)&1?1n:-1n;
        if(kind==="random"||kind==="random-lifts"){
          let X=ga[j],Y=gb[j],half=inv(2n,o.m),ihalf=inv(2n*o.i,o.m),w=o.w*inv(o.w,o.m);
          let v=[mod((X+Y)*half,o.m),mod((X-Y)*ihalf,o.m)],z=[mod((X-Y)*half,o.m),mod((X+Y)*ihalf,o.m)];
          a=add(a,scale(v,w*sgn));b=add(b,scale(z,w*sgn));
        }else{
          let v=[o.g[0],0n],z=[0n,o.g[1]];
          if(kind==="alternating"&&j%2===1){v=mul(v,[0n,1n]);z=mul(z,[0n,1n])}
          a=add(a,scale(v,o.w*sgn));b=add(b,scale(z,o.w*sgn));
        }
      }
      if(kind.startsWith("random")){a=a.map(x=>near(x,M));b=b.map(x=>near(x,M))}
      A.push(a);B.push(b);
    }
    if(kind==="random-lifts"){
      function lift(a){let j=abs(a[0])>=abs(a[1])?0:1,z=a.slice();z[j]+=a[j]>0n?-M:M;return z}
      A=A.concat(A.map(lift));B=B.concat(B.map(lift));
    }
    return {A,B,ps,M,E:M,C:1n,kind,spec};
  }
  function sharp(spec){
    let ps=spec.map(([p,h,r,s])=>{p=BigInt(p);let g=splitPrime(p),k=h+r+s,m=p**BigInt(k);return {p,h,r,s,k,m,g}});
    let E=ps.reduce((a,o)=>a*o.p**BigInt(o.h),1n),C=ps.reduce((a,o)=>a*o.p**BigInt(o.r+o.s),1n),M=C*E;
    let gamma=ps.reduce((a,o)=>mul(a,gpow(o.g,o.h)),[1n,0n]),lambda=ps.reduce((a,o)=>mul(a,mul(gpow(o.g,o.r),gpow(conj(o.g),o.s))),[1n,0n]);
    let b=mul(gamma,[1n,E]),bp=mul(gamma,[1n,-E]),c=conj(gamma),A=[[0n,0n],add(b,c),[E,0n]].map(x=>mul(lambda,x)),B=[b,bp,c].map(x=>mul(lambda,x));
    for(let o of ps){o.i=mod(-o.g[0]*inv(o.g[1],o.p),o.p);let m=o.p;for(let j=1;j<o.k+2*o.h+1;j++){let n=m*o.p;let z=mod(-(o.i*o.i+1n)/m*inv(2n*o.i,o.p),o.p);o.i+=m*z;m=n;assert(mod(o.i*o.i+1n,m)===0n,"lift")}}
    assert(norm(sub(B[0],B[1]))===4n*M*E*E,"sharp");
    return {A,B,ps,M,E,C,kind:"sharp",spec};
  }
  function analyze(c){
    let {A,B,M,E,C,ps,kind,spec}=c;
    assert(A.length===B.length&&new Set(A.concat(B).map(key)).size===A.length+B.length,"cardinality/disjointness");
    let radius2=A.concat(B).reduce((m,a)=>norm(a)>m?norm(a):m,0n),gg=A.concat(B).reduce((g,a)=>ggcd(g,sub(a,A[0])),[0n,0n]),gcdNorm=norm(gg);
    let tc=0;
    for(let o of ps){
      const val=(x)=>{let v=0;if(x===0n)return o.k;while(v<o.k&&x%o.p===0n){x/=o.p;v++}return v};
      let r=o.k,s=o.k;
      for(let a of A)for(let b of B){let d=sub(a,b);r=Math.min(r,val(d[0]+o.i*d[1]));s=Math.min(s,val(d[0]-o.i*d[1]))}
      let h=o.k-r-s;assert(h>0,"not exceptional");o.rActual=r;o.sActual=s;o.hActual=h;o.eActual=o.p**BigInt(h);
      let origin=A[0],q=o.eActual,pr=o.p**BigInt(r),pt=o.p**BigInt(s);
      const f=a=>{let d=sub(a,origin),x=d[0]+o.i*d[1],y=d[0]-o.i*d[1];assert(x%pr===0n&&y%pt===0n,"common");return [mod(x/pr,q),mod(y/pt,q)]};
      let aa=A.map(f),bb=B.map(f),sa=new Set(aa.map(key)),sb=new Set(bb.map(key));
      assert(sa.size===2&&sb.size===2,"lifted corners");let u=[...sa].map(k=>k.split(",").map(BigInt));assert(mod(u[0][0]-u[1][0],o.p)!==0n&&mod(u[0][1]-u[1][1],o.p)!==0n,"unit gaps");
      assert(sb.has(key([u[0][0],u[1][1]]))&&sb.has(key([u[1][0],u[0][1]])),"complement");
      o.ta=aa.map(key);o.tb=bb.map(key);tc+=A.length+B.length;
    }
    assert(ps.reduce((e,o)=>e*o.eActual,1n)===E,"effective period");
    let K=new Set(),K2=new Set(),labelGcd=0n,maxFiber=[0,0],collisionPairs=[0,0],sameTagPairs=[0,0],minPin=[A.length,B.length],checks=0,minD=null;
    function replay(P,T,swap){
      let i=0;for(let a of P){let seen=new Map();for(let j=0;j<T.length;j++){let b=T[j],v=norm(sub(a,b));assert(v>0n&&v%M===0n,"actual norm erasure");
          let w=norm(a)+norm(b)-2n*(a[0]*b[0]+a[1]*b[1]);assert(v===w,"expanded replay");
          if(!swap){K.add(v.toString());K2.add(w.toString());labelGcd=gcd(labelGcd,v)}
          let prev=seen.get(v.toString())||[];
          for(let l of prev){let D=1n,ts=swap?"ta":"tb";for(let o of ps)if(o[ts][j]!==o[ts][l])D*=o.eActual;
            let d2=norm(sub(T[j],T[l])),div=M*E*E/(D**3n);
            assert(d2>0n&&d2%div===0n,"actual weighted collision");
            for(let o of ps)if(o[ts][j]!==o[ts][l]){let lo=o.p**BigInt(o.k-o.hActual);assert(d2%lo===0n&&d2%(lo*o.p)!==0n,"exact different-tag valuation")}
            checks++;collisionPairs[swap?1:0]++;if(D===1n)sameTagPairs[swap?1:0]++;if(minD===null||D<minD)minD=D;
          }
          prev.push(j);seen.set(v.toString(),prev);maxFiber[swap?1:0]=Math.max(maxFiber[swap?1:0],prev.length)
        }
        minPin[swap?1:0]=Math.min(minPin[swap?1:0],seen.size);i++;
      }
    }
    replay(A,B,false);replay(B,A,true);assert(K.size===K2.size&&[...K].every(v=>K2.has(v)),"palette");
    return {spec,kind,n:A.length,K:K.size,edges:A.length*B.length,M,E,C,gcdNorm,labelGcd,radius2,rawSubperiod:radius2<M*M,normalizedSubperiod:radius2<C*E*E,maxFiber,minPin,collisionPairs,sameTagPairs,weightedChecks:checks,minD,tagChecks:tc,sharpWitness:kind==="sharp"?norm(sub(B[0],B[1])):null};
  }
  function localExhaust(p,k){
    let m=p**k,N=m*m,pts=Array.from({length:N},(_,i)=>[i%m,Math.floor(i/m)]),all=(1<<N)-1,nei=pts.map(a=>pts.reduce((s,b,j)=>((a[0]-b[0])*(a[1]-b[1]))%m===0?s|(1<<j):s,0)),val=x=>{let n=0;while(n<k&&x%p===0){x/=p;n++}return n};
    let nb=Array(1<<N);nb[0]=all;for(let a=1;a<=all;a++){let bit=a&-a;nb[a]=nb[a^bit]&nei[31-Math.clz32(bit)]}
    let count=0,regular=0,nondeg=0,deg=0;
    const list=s=>pts.filter((_,i)=>(s>>i)&1);
    for(let a=1;a<=all;a++){let A=list(a);for(let b=nb[a];b;b=(b-1)&nb[a]){let B=list(b);count++;
        let r=k,s=k;for(let x of A)for(let y of B){r=Math.min(r,val(x[0]-y[0]));s=Math.min(s,val(x[1]-y[1]))}
        if(r+s>=k){regular++;continue}let h=k-r-s,q=p**h,pr=p**r,ps=p**s;
        let f=x=>[((x[0]-A[0][0])/pr%q+q)%q,((x[1]-A[0][1])/ps%q+q)%q],aa=A.map(f),bb=B.map(f),base=x=>[x[0]%p,x[1]%p].join(",");
        if(new Set(aa.map(base)).size<2||new Set(bb.map(base)).size<2){deg++;continue}
        let u=[...new Set(aa.map(key))].map(z=>z.split(",").map(Number)),v=new Set(bb.map(key));assert(u.length===2&&v.size===2&&v.has(key([u[0][0],u[1][1]]))&&v.has(key([u[1][0],u[0][1]])),"exhaustive local classification");nondeg++;
      }}
    return {p,k,count,regular,nondeg,deg};
  }
  let specs=[[[5,1],[13,1]],[[5,2],[13,2],[101,2]],[[17,2],[29,2],[401,2],[409,2]],[[5,2],[13,2],[17,2],[101,2],[109,2]],[[13,2],[17,2],[29,2],[101,2],[109,2],[113,2]],[[17,2],[29,2],[37,2],[101,2],[109,2],[113,2],[137,2]],[[101,2],[109,2],[113,2],[137,2],[401,2],[409,2],[421,2],[433,2]]];
  let rows=[];
  for(let spec of specs)for(let kind of ["axial","alternating","random","random-lifts"])rows.push(analyze(corners(spec,kind)));
  for(let spec of [[[5,1,0,0]],[[13,2,1,0]],[[5,2,0,1],[101,1,2,0]],[[17,2,1,2],[29,1,0,1],[401,2,2,0]],[[5,3,2,1],[13,2,0,2],[109,2,1,0]]])rows.push(analyze(sharp(spec)));
  let local=[localExhaust(2,1),localExhaust(3,1),localExhaust(2,2)];
  return {classification:"research-only exact finite data; complete palettes not support counts",rows,local,totals:{configurations:rows.length,edges:rows.reduce((s,r)=>s+r.edges,0),weightedChecks:rows.reduce((s,r)=>s+r.weightedChecks,0),tagChecks:rows.reduce((s,r)=>s+r.tagChecks,0),normalizedSubperiod:rows.filter(r=>r.normalizedSubperiod).length,localConfigurations:local.reduce((s,r)=>s+r.count,0)}}
}
console.log(JSON.stringify(experiment(),(_,v)=>typeof v==='bigint'?v.toString():v,2));
