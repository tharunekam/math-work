function diagonalModel(n){const B=3n*BigInt(n),s=B*B,k=(4n*s-3n)/3n,M=B*(s-4n),C=M*M*k**3n+3n*B*M*k*k+3n*(s-1n)*k+1n,u=B*(B-2n),v=B*(B+2n),x=4n*s-7n,m=(C-1n-k)/k;if(!(u<v&&v<x&&x<m))throw Error('mark order');const r=4n*(2n*s-3n)*(s-1n)*(16n*s**3n-88n*s*s+117n*s-27n)/9n;if(r*r!==(x+1n)*(k*x+1n)*(C*x+1n))throw Error('extra input');return {A:1,n,k:String(k),c:String(C),points:[u,v,x,m].map(String)};}
function saturate(model,limit){
 const A=BigInt(model.A),B=BigInt(model.k),C=BigInt(model.c),abc=[A,B,C],W=A*B*C,E=A*B+B*C+C*A,S=A+B+C,W2=W*W,e1=W*S;
 const abs=n=>n<0n?-n:n,gcd=(a,b)=>{while(b){const c=a%b;a=b;b=c;}return a;},root=n=>{if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const v=(x+n/x)>>1n;if(v>=x)return x;x=v;}};
 function norm(n,y,d){if(d<0n){d=-d;y=-y;}const g=gcd(abs(n),d*d),r=root(g);if(r*r!==g||d%r||y%(g*r))throw Error('projective denominator');return [n/g,y/(g*r),d/r];}
 function add(P,Q){if(!P)return Q;if(!Q)return P;const [p,y,d]=P,[q,t,s]=Q,dd=d*d,ss=s*s;let h=q*dd-p*ss,v=t*dd*d-y*ss*s,den,n,a,b;
 if(!h){if(v||!y)return null;h=2n*y;v=3n*p*p+2n*E*p*dd+e1*dd*dd;den=d*h;n=v*v-h*h*(2n*p+E*dd);a=h*h;b=a*h;}
 else{den=d*s*h;n=v*v-h*h*(p*ss+q*dd+E*dd*ss);a=ss*h*h;b=a*s*h;}
 return norm(n,v*(p*a-n)-y*b,den);}
 function test(P){if(!P)return;const [n,y,d]=P,bot=W*d*d;if(n>0n&&n%bot===0n)marks.add(String(n/bot));for(const c of abc){const ab=W/c,top=(2n*c-S)*bot-ab*n,den=ab*(bot+c*n);if(den&&top%den===0n&&top/den>0n)marks.add(String(top/den));}}
 const input=[0n,...model.points.slice(0,3).map(BigInt),237629n],G=input.map(x=>{const f=(A*x+1n)*(B*x+1n)*(C*x+1n),y=root(f);if(y*y!==f)throw Error('invalid generator');return [W*x,W*y,1n];});const roots=abc.map(x=>-W/x),tors=[null,[roots[0],0n,1n],[roots[1],0n,1n],[roots[2],0n,1n]],neg=P=>P?[P[0],-P[1],P[2]]:null;
function half(P){if(!P)return null;const [x,y,d]=P,z=roots.map(e=>x-e*d*d);if(z.some(t=>t<0n))return null;const sq=z.map(root);if(sq.some((v,k)=>v*v!==z[k]))return null;let best=null,score=Infinity;for(const i of [-1n,1n])for(const j of [-1n,1n])for(const k of [-1n,1n]){const a=i*sq[0],b=j*sq[1],c=k*sq[2];if(a*b*c!==-y)continue;const u=a*b+b*c+c*a,Q=norm(x+u,-y-(a+b+c)*u,d),D=add(Q,Q);if(!D||D.some((v,t)=>v!==P[t]))throw Error('invalid halving');const h=abs(Q[0]).toString(2).length+Q[2].toString(2).length;if(h<score){score=h;best=Q;}}return best;}
const steps=[],seen=new Set;for(let round=0;round<10;round++){const key=G.map(P=>P.map(String).join(',')).join('/');if(seen.has(key))break;seen.add(key);const candidates=[],dependencies=[];for(let m=1;m<2**G.length;m++){let p=null;for(let i=0;i<G.length;i++)if(m&(1<<i))p=add(p,G[i]);for(let t=0;t<4;t++){const P=add(p,tors[t]);if(!P){dependencies.push([m,t]);continue;}const Q=half(P);if(!Q)continue;const ix=G.findIndex((z,i)=>!!(m&(1<<i))),QH=abs(Q[0]).toString(2).length+Q[2].toString(2).length;candidates.push({m,t,ix,Q,QH});}}
 if(dependencies.length){steps.push({round,dependencies,candidates:candidates.map(z=>[z.m,z.t,z.Q.map(String)])});break;}if(!candidates.length){steps.push({round,candidates:[]});break;}const choice=candidates.sort((a,b)=>a.QH-b.QH)[0];G[choice.ix]=choice.Q;steps.push({round,count:candidates.length,choice:[choice.m,choice.t,choice.ix,choice.Q.map(String)]});}
return {steps,G:G.map(z=>z.map(String))};}
function wordPool(model,limit){
 const A=BigInt(model.A),B=BigInt(model.k),C=BigInt(model.c),abc=[A,B,C],W=A*B*C,E=A*B+B*C+C*A,S=A+B+C,W2=W*W,e1=W*S;
 const abs=n=>n<0n?-n:n,gcd=(a,b)=>{while(b){const c=a%b;a=b;b=c;}return a;},root=n=>{if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const v=(x+n/x)>>1n;if(v>=x)return x;x=v;}};
 function norm(n,y,d){if(d<0n){d=-d;y=-y;}const g=gcd(abs(n),d*d),r=root(g);if(r*r!==g||d%r||y%(g*r))throw Error('projective denominator');return [n/g,y/(g*r),d/r];}
 function add(P,Q){if(!P)return Q;if(!Q)return P;const [p,y,d]=P,[q,t,s]=Q,dd=d*d,ss=s*s;let h=q*dd-p*ss,v=t*dd*d-y*ss*s,den,n,a,b;
 if(!h){if(v||!y)return null;h=2n*y;v=3n*p*p+2n*E*p*dd+e1*dd*dd;den=d*h;n=v*v-h*h*(2n*p+E*dd);a=h*h;b=a*h;}
 else{den=d*s*h;n=v*v-h*h*(p*ss+q*dd+E*dd*ss);a=ss*h*h;b=a*s*h;}
 return norm(n,v*(p*a-n)-y*b,den);}
 function test(P){if(!P)return;const [n,y,d]=P,bot=W*d*d;if(n>0n&&n%bot===0n)marks.add(String(n/bot));for(const c of abc){const ab=W/c,top=(2n*c-S)*bot-ab*n,den=ab*(bot+c*n);if(den&&top%den===0n&&top/den>0n)marks.add(String(top/den));}}
 const input=[0n,...model.points.slice(0,3).map(BigInt)],G=input.map(x=>{const f=(A*x+1n)*(B*x+1n)*(C*x+1n),y=root(f);if(y*y!==f)throw Error('invalid generator');return [W*x,W*y,1n];});const pm=G.map(P=>{const a=[null];for(let j=1;j<=limit;j++)a.push(add(a.at(-1),P));return a;});const neg=P=>P?[P[0],-P[1],P[2]]:null,marks=new Set;let words=0;
 function rec(i,left,P,active){if(i===G.length){words++;test(P);return;}rec(i+1,left,P,active);for(let j=1;j<=left;j++){rec(i+1,left-j,add(P,pm[i][j]),true);if(active)rec(i+1,left-j,add(P,neg(pm[i][j])),true);}}
 rec(0,limit,null,false);for(const z of marks){const x=BigInt(z),f=(A*x+1n)*(B*x+1n)*(C*x+1n);if(root(f)**2n!==f)throw Error('output mismatch');}
 return {A:model.A,k:model.k,limit,words,marks:[...marks].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)};}
function compactHeightSearch(tracks,N,X,bound){
 const B=Math.ceil(X/32),prime=[];for(let p=5;p<=bound;p+=2){let ok=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){ok=false;break;}if(ok)prime.push(p);}
 const reports=[];
 for(const t of tracks){const A=t.A,fix=[1],N0=N*B,masks=new Uint32Array(N0).fill(0xffffffff);for(let ix=0;ix<N;ix++){for(const x of fix)masks[ix*B+((x-1)>>5)]&=~(1<<((x-1)%32));if(X%32)masks[ix*B+B-1]&=2**(X%32)-1;}
 let survivors=null;
 for(const p of prime){const P=BigInt(p),red=z=>Number(BigInt(z)%P),c3=33177600/A**2,c2=311040/A;const sq=new Uint8Array(p);for(let i=0;i<p;i++)sq[i*i%p]=1;const pp=new Uint8Array(p*p);for(let k=0;k<p;k++){const Z=9*k*k%p,B=3*k%p,iv3=(p%3===1?(2*p+1)/3:(p+1)/3),b=((4*Z-3+p)%p)*iv3%p,M=B*((Z-4+p)%p)%p,c=(((M*M%p*b+3*B*M)*b+3*(Z-1+p))*b+1)%p;for(let i=0;i<p;i++){const x=(((4*Z-6+p)*i%p)*i-1+2*p)%p;pp[k*p+i]=sq[(((x+1)*(b*x+1))%p)*((c*x+1)%p)%p];}}
 let a=red(t.k0),b=red(t.k1),T=red(t.T),C=red(t.C),seq=new Uint32Array(N);for(let j=0;j<N;j++){seq[j]=a;const n=(T*b-a+C+p)%p;a=b;b=n;}
 if(survivors!==null){survivors=survivors.filter(z=>pp[seq[Math.floor(z/X)]*p+(z%X+1)%p]);if(!survivors.length)break;continue;}
 const tab=new Uint32Array(p*B);for(let k=0;k<p;k++)for(let x=1;x<=X;x++)if(pp[k*p+x%p])tab[k*B+((x-1)>>5)]|=1<<((x-1)%32);
 let nz=0;for(let j=0;j<N;j++){const o=j*B,v=seq[j]*B;for(let k=0;k<B;k++)if(masks[o+k]&=tab[v+k])nz++;}
 if(nz<N*B/64){survivors=[];for(let j=0;j<N;j++)for(let k=0;k<B;k++){let v=masks[j*B+k];while(v){const bit=31-Math.clz32(v&-v);survivors.push(j*X+k*32+bit);v=(v&(v-1))>>>0;}}}
 }
 if(survivors===null){survivors=[];for(let ix=0;ix<N;ix++)for(let x=1;x<=X;x++)if(masks[ix*B+((x-1)>>5)]&(1<<((x-1)%32)))survivors.push(ix*X+x-1);}
 reports.push({A,seed:t.seed,e:t.e,tests:N*(X-1),survivors:survivors.map(z=>[Math.floor(z/X),z%X+1])});}return {N,X,bound,reports,cases:tracks.length*N*(X-1)};
}
const sat=saturate(diagonalModel(1),0),mode=process.argv[2]??'saturation';if(mode==='saturation'){if(sat.steps.length!==2||sat.steps[0].count!==1||sat.steps[1].candidates.length)throw Error('halving replay');console.log(JSON.stringify(sat));}else if(mode==='words'){let words=0;for(let n=1;n<=1024;n++){const w=wordPool(diagonalModel(n),6);words+=w.words;if(w.marks.length!==4)throw Error('additional point');}console.log(JSON.stringify({models:1024,words}));}else if(mode==='multipliers'){for(let i=0;i<4;i++){const k=i*50000+1,r=compactHeightSearch([{A:1,seed:'dilation',e:i,k0:String(k),k1:String(k+1),T:'2',C:'0'}],50000,8192,997);console.log(JSON.stringify(r));}}else throw Error('unknown mode');
