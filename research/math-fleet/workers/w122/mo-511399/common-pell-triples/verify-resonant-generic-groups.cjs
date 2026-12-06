'use strict';
// Exact modular factorization and Hensel recombination, split descent, point heights, finite-field saturation.
function Qtrim(a){while(a.length>1&&!a.at(-1))a.pop();return a}

function Qscale(a,t){return Qtrim(a.map(x=>x*t))}

function Qadd(a,b){return Qtrim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)))}

function Qsub(a,b){return Qadd(a,Qscale(b,-1n))}

function Qmul(a,b){let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return Qtrim(c)}

function bigGcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}

function primitive(a){let g=a.reduce(bigGcd,0n);return g?a.map(x=>x/g*(a.at(-1)>0n?1n:-1n)):a}

function divides(f,a){a=primitive(a);while(String(a)!=='0'&&a.length>=f.length)a=primitive(Qsub(Qscale(a,f.at(-1)),[...Array(a.length-f.length).fill(0n),...Qscale(f,a.at(-1))]));return String(a)==='0'}

function makeFamily(hh){
 const h=BigInt(hh),H=h*h,B=(H-1n)/2n,G=h*(H-1n),da=H*B*B,de=H*H,den0=2n*da;
 const A={v:[-B*B,0n,1n],d:da},E={v:[-((B+1n)**2n),0n,1n],d:de},ab=Qscale([H-B*B,H+B*B],G),step=[-2n,0n,4n];
 let V=[0n],U=Qsub(ab,[0n,2n*den0]);for(let j=1;j<(hh+1)/2;j++)[V,U]=[U,Qadd(Qsub(Qmul(step,U),V),Qscale(ab,2n))];
 let w=Qsub(Qadd(U,V),ab);if(w[0]||w.some(x=>x%2n))throw Error('Pell W');
 const nn=[H-2n*(B+1n)**2n,0n,2n],den=den0*H**h;
 function comp(a){let o=[0n],np=[1n];for(let i=0;i<a.length;i++){o=Qadd(o,Qscale(np,a[i]*H**BigInt(hh-i)));np=Qmul(np,nn)}return o}
 let c=comp(Qadd(Qadd(U,V),w.slice(1))),dc=den*G,gg=c.reduce(bigGcd,dc),C={v:c.map(v=>v/gg),d:dc/gg};
 const diff=(a,b)=>primitive(Qsub(Qscale(a.v,b.d),Qscale(b.v,a.d))),lcm=(a,b)=>a/bigGcd(a,b)*b;
 const d=lcm(lcm(da,de),C.d), coeff=[A,E,C].map(t=>Qscale(t.v,d/t.d)), roots=[[0,1],[0,2],[1,2]].map(([i,j])=>Qscale(Qmul(coeff[i],coeff[j]),-1n));
 const aec=Qscale(Qmul(Qmul(A.v,E.v),C.v),d*d),D=A.d*E.d*C.d;
 let sections=[[[0n],1n],[[H],1n],[Qscale(comp(V),G),den],[Qscale(comp(U),G),den]].map(([x,q])=>[Qmul(aec,x),D*q]);
 return {h:hh,roots,sets:[diff(C,E),diff(C,A),primitive(C.v),diff(E,A)],sections};
}

function rationalFactors(f,p){
 const P=BigInt(p),trim=a=>{while(a.length>1&&!a.at(-1))a.pop();return a},eq=(a,b)=>String(a)===String(b);
 const mod=x=>(x%p+p)%p,red=x=>Number((x%P+P)%P);
 const plus=(a,b,sign=1)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]||0)+sign*(b[i]||0))));
 const scale=(a,k)=>trim(a.map(x=>mod(x*k)));
 const times=(a,b)=>{let c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);return trim(c)};
 const inv=x=>{let a=mod(x),b=p,u=1,v=0;while(b){let t=Math.floor(a/b);[a,b]=[b,a-t*b];[u,v]=[v,u-t*v]}if(a!==1)throw Error('nonunit');return mod(u)};
 function div(a,b){a=a.slice();let q=Array(Math.max(1,a.length-b.length+1)).fill(0),iv=inv(b.at(-1));while(a.length>=b.length&&!eq(a,[0])){let d=a.length-b.length,c=mod(a.at(-1)*iv);q[d]=c;for(let i=0;i<b.length;i++)a[i+d]=mod(a[i+d]-c*b[i]);trim(a)}return [trim(q),a]}
 const rem=(a,b)=>div(a,b)[1],mon=a=>scale(a,inv(a.at(-1))),gcd=(a,b)=>{while(!eq(b,[0]))[a,b]=[b,rem(a,b)];return mon(a)};
 function pow(a,k,b){let r=[1];while(k){if(k&1n)r=rem(times(a,r),b);a=rem(times(a,a),b);k>>=1n}return r}
 function polyInv(a,b){let u=[1],v=[0];while(!eq(b,[0])){let[q,r]=div(a,b);[a,b]=[b,r];[u,v]=[v,plus(u,times(q,v),-1)]}if(a.length!==1)throw Error('coprime');return scale(u,inv(a[0]))}
 const fac=[];function split(a,d){if(a.length===d+1){fac.push(mon(a));return}for(let i=0;i<4*p;i++){let x=i<p?[i,1]:[i%p,1,Math.floor(i/p)],b=gcd(a,plus(pow(x,(P**BigInt(d)-1n)/2n,a),[1],-1));if(b.length>1&&b.length<a.length){split(b,d);split(div(a,b)[0],d);return}}throw Error('equal-degree split')}
 let a=mon(f.map(red)),x=[0,1];if(!red(f.at(-1))||gcd(a,a.slice(1).map((u,i)=>mod(u*(i+1)))).length>1)throw Error('bad factor prime');
 for(let d=1;2*d<=a.length-1;d++){x=pow(x,P,a);let b=gcd(a,plus(x,[0,1],-1));if(b.length>1){split(b,d);a=div(a,b)[0];x=rem(x,a)}}if(a.length>1)fac.push(mon(a));
 function exact(a,b){a=a.slice();let q=Array(a.length-b.length+1).fill(0n);while(a.length>=b.length&&String(a)!=='0'){let d=a.length-b.length,k=a.at(-1)/b.at(-1);if(k*b.at(-1)!==a.at(-1))return null;q[d]=k;for(let i=0;i<b.length;i++)a[i+d]-=k*b[i];trim(a)}return String(a)==='0'?q:null}
 function recombine(z,ff){if(ff.length<=1)return[z];const leading=z.at(-1),li=inv(red(leading)),bound=leading*2n**BigInt(z.length+1)*z.reduce((s,u)=>s+(u<0n?-u:u),0n);
 for(let mask=1;mask<(1<<ff.length)-1;mask+=2){let left=ff.filter((_,i)=>mask>>i&1),right=ff.filter((_,i)=>!(mask>>i&1)),u=left.reduce(times,[1]),v=right.reduce(times,[1]),U=u.map(BigInt),V=v.map(BigInt),M=P,h=rem(polyInv(v,u),u);
 while(M<=bound){let prod=Qmul(U,V),err=trim(z.map((y,i)=>{const e=y-leading*(prod[i]||0n);if(e%M)throw Error('Hensel');return mod(red(e/M)*li)})),du=rem(times(err,h),u),[dv,r]=div(plus(err,times(du,v),-1),u);if(String(r)!=='0')throw Error('lift');U=U.map((t,i)=>t+M*BigInt(du[i]||0));V=V.map((t,i)=>t+M*BigInt(dv[i]||0));M*=P}
 let part=primitive(U.map(c=>{let t=leading*c%M;return 2n*t>M?t-M:t})),rest=exact(z,part);if(rest)return [...recombine(part,left),...recombine(rest,right)];}return[z]}
 const out=recombine(f,fac);if(!eq(out.reduce(Qmul,[1n]),f))throw Error('rational factors');return out.sort((a,b)=>a.length-b.length||(String(a)<String(b)?-1:String(a)>String(b)?1:0));
}

function isPrime(n){for(let p=2;p*p<=n;p++)if(n%p===0)return false;return n>1}
function kummerAndHeights(h,primes){
 const F=makeFamily(h),fs=F.sets.map((v,i)=>rationalFactors(v,primes[i])),f=fs.flat(),pairs=fs.flatMap((s,j)=>s.map(()=>j===0?[0,1]:j===1?[0,2]:[1,2])),roots=F.roots;
 if(new Set(f.map(String)).size!==f.length)throw Error('common horizontal factors');
 const mult=f.map((s,j)=>{const[i,k]=pairs[j],g=Qsub(roots[i],roots[k]);return divides(Qmul(s,s),g)?2:1}),deg=f.map(q=>q.length-1);
 const constants=new Set(['-1']),contents=[];for(let [i,k]of [[0,1],[0,2],[1,2]]){const r=Qsub(roots[i],roots[k]);let m=r.reduce(bigGcd,0n);contents.push(String(m));
 for(let p=2n;p*p<=m;p++)if(m%p===0n){constants.add(String(p));while(m%p===0n)m/=p}if(m>1n)constants.add(String(m));
 let product=[1n];f.forEach((s,j)=>{if(String(pairs[j])===String([i,k]))for(let v=0;v<mult[j];v++)product=Qmul(s,product)});if(String(product)!==String(primitive(r)))throw Error('factor mult');}
 const n=f.length,cs=Array.from(constants).map(BigInt),width=n+2*cs.length,rows=[],masks=[],basis=[];
 const insert=(mask,w)=>{let z=mask;for(let j=0;j<width;j++)if(z>>BigInt(j)&1n){if(basis[j])z^=basis[j];else{basis[j]=z;masks.push(String(mask));rows.push(w);return}}};
 let inf=roots.map(a=>a.length-1===2*h+2?a.at(-1):0n);if(roots.some(a=>a.length-1>2*h+2)||new Set(inf.map(String)).size!==3)throw Error('bad infinity');
 for(let i=0;i<2;i++){let z=0n;for(let j=0;j<n;j++)if(pairs[j].includes(i)&&deg[j]%2)z|=1n<<BigInt(j);insert(z,['infinity',i]);}
 for(let p=3;p<650&&rows.length<width-5;p++){if(cs.includes(BigInt(p))||!isPrime(p))continue;let P=BigInt(p),md=a=>(a%p+p)%p,ev=(q,x)=>q.reduceRight((t,c)=>md(t*x+Number(c%P)),0),sq=new Set(Array.from({length:p-1},(_,i)=>(i+1)**2%p)),d=f.map(q=>q.slice(1).map((c,k)=>c*BigInt(k+1)));
 for(let x=0;x<p;x++){let v=f.map(q=>ev(q,x)),ids=v.flatMap((u,i)=>u===0?[i]:[]);if(ids.length!==1)continue;let j=ids[0];if(!ev(d[j],x))continue;let[i,k]=pairs[j],l=3-i-k,r=roots.map(q=>ev(q,x));if(r[i]!==r[k]||r[i]===r[l])continue;
 let z=sq.has(md(r[i]-r[l]))?0n:1n<<BigInt(j);f.forEach((_,t)=>{if(pairs[t].includes(l)&&!sq.has(v[t]))z^=1n<<BigInt(t)});cs.forEach((u,t)=>{if(!sq.has(md(Number(u%P)))){if(l!==1)z^=1n<<BigInt(n+t);if(l!==0)z^=1n<<BigInt(n+cs.length+t)}});insert(z,[p,x,j]);}}
 if(width-rows.length!==5)throw Error('rank bound '+h+': '+(width-rows.length-2));
 const fibersI2=deg.reduce((a,d,i)=>a+(mult[i]===1?d:0),0),fibersI4=deg.reduce((a,d,i)=>a+(mult[i]===2?d:0),0);
 if(fibersI4!==4||fibersI2!==6*h-2)throw Error('fiber census');
 const heights=F.sections.map(([X,q],t)=>{let O=t===0?0:Math.max(0,(X.length-1-2*(h+1))/2),local=f.map((s,j)=>{let[i,k]=pairs[j],v=Qsub(X,Qscale(roots[i],q)),w=Qsub(X,Qscale(roots[k],q));if(!divides(s,v))return 0;if(!divides(s,w))throw Error('other member');if(mult[j]===1)return 2;return divides(Qmul(s,s),v)&&divides(Qmul(s,s),w)?4:3});return {O,local,height4:8*(h+1)+8*O-local.reduce((t,v,j)=>t+v*deg[j],0)}});
 if(String(heights.map(t=>t.height4))!==String([4*h-4,4*h+2,12*h-12,12*h+4]))throw Error('height formula');
 const gram4=[[4*h-4,0,-2],[0,4*h+2,0],[-2,0,2*h]],det=(4*h+2)*(8*h*(h-1)-4),risk=[2];let v=det;for(let p=2;p*p<=v;p++){let a=0;while(v%p===0){v/=p;a++}if(p>2&&a>=2)risk.push(p);}
 return {h,primes,horizontalFactors:f.map(q=>q.map(String)),pairs,mult,contents,constants:cs.map(String),width,binaryRank:rows.length,rows,masks,fibersI2,fibersI4,heights,gram4,det,risk};
}

function saturation(hh,risks){
 const h=BigInt(hh),H=h*h,B=(H-1n)/2n,T=1n+2n*H,g=h*(H-1n),A=(T*T-1n)/H,E=(B*B*A-1n)/H,a=g*A,b=g*E,N=1n+2n*H*E;
 let P=1n,Q=1n;for(let j=0;j<(hh+1)/2;j++)[P,Q]=[N*P-a*Q,-b*P+N*Q];let u=(P*P-1n)/a,w=N*u+P*Q,C=(a+b+2n*(N+1n)*w)/g,D=A*E*C,v=((N*P+a*Q)**2n-1n)/a,line=v+(1n-N)*w-N*u;
 let left=risks.map(l=>Array.from({length:l**(l===2?5:3)-1},(_,i)=>i+1)),witness=risks.map(()=>[]),orders=[],gcd=0;const complete=()=>gcd===4&&orders.every(([q])=>orders.some(([r,n])=>r!==q&&n%q!==0));
 for(let p=5;p<6000;p++){if(!isPrime(p))continue;const mod=x=>(x%p+p)%p,PB=BigInt(p),red=x=>Number((x%PB+PB)%PB),inv=x=>{let a=mod(x),b=p,u=1,v=0;while(b){let k=Math.floor(a/b);[a,b]=[b,a-k*b];[u,v]=[v,u-k*v]}if(a!==1)throw Error('finite inverse');return mod(u)};
 const roots=[-E*C,-A*C,-A*E].map(red),d=[P,Q,u+w].map(red);if(new Set(roots).size<3||!red(D)||!red(g)||d.some(v=>!v))continue;
 const aa=mod(-roots.reduce((a,b)=>a+b,0)),bb=mod(roots[0]*roots[1]+roots[0]*roots[2]+roots[1]*roots[2]),cy=x=>mod(mod((x-roots[0])*(x-roots[1]))*(x-roots[2]));
 function add(U,V){if(!U)return V;if(!V)return U;let[x,y]=U,[z,w]=V;if(x===z&&!mod(y+w))return null;let s=x===z?mod((3*x*x+2*aa*x+bb)*inv(2*y)):mod((w-y)*inv(z-x)),t=mod(s*s-aa-x-z);return[t,mod(s*(x-t)-y)]}
 function mul(P,k){let R=null;while(k){if(k%2)R=add(P,R);P=add(P,P);k=Math.floor(k/2)}return R}
 const P0=[0,red(D)],PH=[red(D*H),red(D*T*((N+1n)*P+a*Q)/2n)],U=[red(D*g*u),red(D*(w-N*u)*(u+w))],S=add(P0,U);if(!S||!S[1])continue;
 const r=[A,E,C].map((v,i)=>mod((red(v)-red(line)*inv(red(g)))*inv(d[i])));if(r.some((v,i)=>mod(v*v)!==mod(S[0]-roots[i])))throw Error('halving radicals');
 if(mod(r[0]*r[1]*r[2])!==mod(-S[1]))r[0]=mod(-r[0]);let t=mod(r[0]*r[1]+r[0]*r[2]+r[1]*r[2]),L=[mod(S[0]+t),mod(-S[1]-t*(r[0]+r[1]+r[2]))];
 const gens=[P0,PH,L,[roots[0],0],[roots[1],0]];if(String(add(L,L))!==String(S)||gens.some(([x,y])=>mod(y*y)!==cy(x)))throw Error('signed points');
 let sq=new Map();for(let i=0;i<p;i++)sq.set(i*i%p,i);let ps=[null];for(let x=0;x<p;x++){let y=sq.get(cy(x));if(y!==undefined){ps.push([x,y]);if(y)ps.push([x,p-y]);}}
 let ng=Number(bigGcd(BigInt(gcd),BigInt(ps.length)));if(!gcd||ng<gcd||(gcd===4&&!complete())){gcd=ng;orders.push([p,ps.length]);}
 risks.forEach((l,k)=>{if(l===p||ps.length%l||!left[k].length)return;let n=l===2?5:3,gs=gens.slice(0,n).map(P=>Array.from({length:l},(_,i)=>mul(P,i))),ms=new Set(ps.map(P=>String(mul(P,l)))),next=[],killed=[];
 for(let w of left[k]){let u=w,pnt=null;for(let i=0;i<n;i++){pnt=add(pnt,gs[i][u%l]);u=Math.floor(u/l)}(ms.has(String(pnt))?next:killed).push(w)}if(killed.length){witness[k].push([p,ps.length,killed]);left[k]=next;}});
 if(complete()&&left.every(a=>!a.length))break;
 }
 if(!complete()||left.some(a=>a.length))throw Error('torsion or index at '+hh);
 return {goodSpecialization:String(T),torsionCounts:orders,indexWitnesses:risks.map((l,i)=>({l,rows:witness[i]}))};
}
const modularPrimes=[[5,389,389,389,389],[7,389,389,389,389],[9,389,389,389,389],[11,389,389,389,389],[13,59,73,67,53],[15,73,61,127,53],[17,71,103,71,59],[19,97,113,139,53],[21,71,61,73,71],[23,127,71,97,53],[25,97,83,73,59],[27,127,137,83,61],[29,73,61,101,53],[31,71,67,83,53]];
function verifyRow([h,...primes]) { const result=kummerAndHeights(h,primes); return {...result,...saturation(h,result.risk)}; }
if (require.main === module) { const rows=modularPrimes.map(verifyRow); console.log(JSON.stringify({field:'Q(T)',freeBasis:['P0','PH','L'],torsion:'C2 x C2',rows},null,2)); }
module.exports={verifyRow,modularPrimes};
