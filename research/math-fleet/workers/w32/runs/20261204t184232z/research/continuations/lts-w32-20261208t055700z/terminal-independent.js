function terminalIndependent() {
  const check=(v,s)=>{if(!v)throw Error(s)}, mod=(x,p)=>((x%p)+p)%p;
  function gcd(a,b){while(b!==0n)[a,b]=[b,a%b];return a<0n?-a:a}
  function power(a,k,p){let x=1n;a=mod(a,p);while(k){if(k&1n)x=x*a%p;a=a*a%p;k>>=1n}return x}
  function isprime(n){check(n>=0n&&n<2n**64n,"64 bit prime range");if(n<2n)return false;for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n])if(n%p===0n)return n===p;let d=n-1n,s=0;while((d&1n)===0n){d>>=1n;s++}for(const a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){if(a%n===0n)continue;let x=power(a,d,n);if(x===1n||x===n-1n)continue;let yes=false;for(let k=1;k<s;k++){x=x*x%n;if(x===n-1n){yes=true;break}}if(!yes)return false}return true}
  function sqrt(n){check(n>=0n,"sqrt");if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){const y=(x+n/x)/2n;if(y>=x)return x;x=y}}
  function small(lo,count){const a=[];for(let p=BigInt(lo);p<=2n*BigInt(lo);p++)if(p%4n===1n&&isprime(p)){for(let x=1n;x*x<p;x+=2n){const y=sqrt(p-x*x);if(y>0n&&y%2n===0n&&x*x+y*y===p){a.push([p,x,y]);break}}if(a.length===count)return a}throw Error("small block")}
  function large(X,count){let x=sqrt(X)+1n;if(x%2n===0n)x++;const a=[];for(let y=2n;x*x+y*y<=2n*X;y+=2n){const p=x*x+y*y;if(isprime(p)){a.push([p,x,y]);if(a.length===count)return a}}throw Error("large block")}
  const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], N=([a,b])=>a*a+b*b, prod=a=>a.reduce((x,y)=>x*y,1n);
  const res=(z,p,I)=>mod(z[0]+I*z[1],p);
  function build(h,L,ts,t,early,terminal,earlySign,u){
    const all=[...early.flat(),...terminal],q=prod(all.map(x=>x[0])),fac=new Map(all.map(([p,x,y])=>[p,[x,y]]));
    const words=[[],[]];
    for(const color of [0,1])for(let g=0;g<h;g++)for(let e=0;e<L;e++){
      let F=[1n,0n],G=[1n,0n];const S=new Map(),groups=[];
      for(let j=0;j<early.length;j++){
        const T=ts[j],P=early[j],shift=color===0?e:0,group=[];
        for(let r=0;r<T;r++){const [p,x,y]=P[(g*T+shift+r)%P.length],sgn=color===0?earlySign:-earlySign*(r===e?-1:1);F=mul(F,[x,BigInt(sgn)*y]);S.set(p,sgn);group.push(p)}
        groups.push(group);
      }
      const T=terminal.slice(g*t,(g+1)*t).map(([p,x,y])=>{const s=color===0?1:-1;G=mul(G,[x,BigInt(s)*y]);S.set(p,s);return p});
      const D=mul(F,G),norm=N(D);check(q%norm===0n,"norm divides q");
      // Alternative coordinates: scalar q/N(D) times conjugate denominator.
      const w=q/norm;let z=[w*D[0],-w*D[1]];z=color===0?z.map(x=>x*BigInt(u)):[-z[1],z[0]];
      words[color].push({g,e,F,G,D,z,S,early:groups,T});
    }
    check(new Set(words.flat().map(w=>w.z.join(","))).size===2*h*L,"disjoint");
    for(let j=0;j<early.length;j++)check(new Set(words[0].map(w=>w.early[j].join(","))).size===h*L,"singleton support fibers");
    return {q,fac,A:words[0],B:words[1]};
  }
  function verify(h,L,ts,t,early,terminal,earlySign,u,R2,strict){
    const {q,fac,A,B}=build(h,L,ts,t,early,terminal,earlySign,u),n=A.length;
    check(u%2&&gcd(BigInt(u),q)===1n,"admissible scale");
    const pmin=terminal.reduce((a,b)=>a<b[0]?a:b[0],terminal[0][0]);
    check(A.every(a=>N(a.F)<=R2),"earlier norm bound");if(strict)check(pmin>4n*R2,"strict separation");
    const palette=new Set(),erase=new Map();let G=0n,C=0,Bad=0,checks=0,badmax=0,maxpin=0,outside_checks=0;
    for(const a of A){
      const low=new Map(),hist=new Map();let pbad=0;
      for(let bi=0;bi<B.length;bi++){
        const b=B[bi],label=N(a.z)+N(b.z)-2n*(a.z[0]*b.z[0]+a.z[1]*b.z[1]);palette.add(label);G=gcd(G,label);hist.set(label,(hist.get(label)||0)+1);
        for(const p of fac.keys()){const sa=a.S.get(p),sb=b.S.get(p);if(sa===undefined&&sb===undefined)check(label%(p*p)===0n,"both full");else if(sa!==undefined&&sb!==undefined)check((label%p!==0n)===(sa!==sb),"shared");else check(label%p===0n,"single");checks++}
        let e=0;
        for(const p of b.T)if(a.T.includes(p))check(label%p!==0n,"opposite terminal");else{
          const [x,y]=fac.get(p),I=mod(-x*power(y,p-2n,p),p),eq=mod(res(a.D,p,I)+I*BigInt(u)*res(b.D,p,I),p)===0n;
          check(eq===(label%(p*p)===0n),"exact terminal cancellation");outside_checks++;
          if(eq){e++;C++;const key=bi+","+p+","+a.g;erase.set(key,(erase.get(key)||0)+1)}
        }
        if(low.has(label)){const [ee,gg]=low.get(label);check(ee===e&&(e>=t||gg===b.g),"terminal decoder")}else low.set(label,[e,b.g]);
        if(e>=t)pbad++;
      }
      Bad+=pbad;badmax=Math.max(badmax,pbad);maxpin=Math.max(maxpin,...hist.values());
    }
    check([...fac.keys()].every(p=>G%p!==0n),"allocated primitive");check(2*palette.size*n>=n*n-Bad&&Bad*t<=C,"actual bound");
    const mx=Math.max(0,...erase.values());if(strict)check(mx<=1&&C<=n*t*(h-1)&&Bad<=n*(h-1)&&2*palette.size>=n-h+1,"terminal packing");
    return {h,L,ts,t,n,u,R2:String(R2),pmin:String(pmin),strict,K:palette.size,gcd:String(G),C,Bad,max_erasing_fiber:mx,maxpin,badmax,checks,outside_checks,pairs:n*n,terminal_primes:terminal.map(x=>x.map(String)),early_primes:early.map(P=>P.map(x=>Number(x[0])))};
  }
  const scopes=[];
  for(const [h,L,ts,t,los] of [[3,2,[2,2],2,[100,500]],[3,3,[3,3],3,[100,1000]],[5,3,[3,3],4,[200,1000]],[10,2,[2,2],3,[500,3000]],[20,2,[2,2],3,[1000,10000]]]){
    const early=los.map((lo,j)=>small(lo,h*ts[j])),R2=prod(early.map((P,j)=>P[P.length-1][0]**BigInt(ts[j]))),terminal=large(4n*R2+1n,h*t);
    for(const u of [1,3,7])scopes.push(verify(h,L,ts,t,early,terminal,1,u,R2,true));
  }
  const h=3,L=2,ts=[2,2],t=2,early=[100,500].map((lo,j)=>small(lo,h*ts[j])),terminal=small(2677,h*t);
  [terminal[0],terminal[2]]=[terminal[2],terminal[0]];
  const {q,fac,A,B}=build(h,L,ts,t,early,terminal,-1,1),a=A[0],a1=A[1],b=B[2],p=2677n,[x,y]=fac.get(p),I=mod(-x*power(y,p-2n,p),p);
  check(res(a.D,p,I)===res(a1.D,p,I)&&res(a.D,p,I)!==0n,"low-height duplicate");
  let u=mod(I*res(a.D,p,I)*power(res(b.D,p,I),p-2n,p),p);if(u%2n===0n)u+=p;while(gcd(u,q)!==1n)u+=2n*p;
  const R2=prod(early.map((P,j)=>P[P.length-1][0]**BigInt(ts[j])));
  const result=verify(h,L,ts,t,early,terminal,-1,Number(u),R2,false);check(result.max_erasing_fiber>=2,"actual repeated erasing pins");scopes.push(result);
  return {scopes,low_height_counterexample:{p:Number(p),u:Number(u),root:Number(I),F:[a.F.map(Number),a1.F.map(Number)],difference:[Number(a.F[0]-a1.F[0]),Number(a.F[1]-a1.F[1])],A_group:0,B_group:1,B_word:0}};
}
console.log(JSON.stringify(terminalIndependent(),null,2));
