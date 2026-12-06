import {readFileSync} from 'node:fs';
function compactHeightSearch(tracks,N,X,bound){
 const B=Math.ceil(X/32),prime=[];for(let p=5;p<=bound;p+=2){let ok=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){ok=false;break;}if(ok)prime.push(p);}
 const reports=[];
 for(const t of tracks){const A=t.A,fix=[288/A,360/A],N0=N*B,masks=new Uint32Array(N0).fill(0xffffffff);for(let ix=0;ix<N;ix++){for(const x of fix)masks[ix*B+((x-1)>>5)]&=~(1<<((x-1)%32));if(X%32)masks[ix*B+B-1]&=2**(X%32)-1;}
 let survivors=null;
 for(const p of prime){const P=BigInt(p),red=z=>Number(BigInt(z)%P),c3=33177600/A**2,c2=311040/A;const sq=new Uint8Array(p);for(let i=0;i<p;i++)sq[i*i%p]=1;const pp=new Uint8Array(p*p);for(let k=0;k<p;k++){const c=(((c3%p*k+c2)*k+969)*k+A)%p;for(let x=0;x<p;x++)pp[k*p+x]=sq[(((A*x+1)*(k*x+1))%p)*((c*x+1)%p)%p];}
 let a=red(t.k0),b=red(t.k1),T=red(t.T),C=red(t.C),seq=new Uint32Array(N);for(let j=0;j<N;j++){seq[j]=a;const n=(T*b-a+C+p)%p;a=b;b=n;}
 if(survivors!==null){survivors=survivors.filter(z=>pp[seq[Math.floor(z/X)]*p+(z%X+1)%p]);if(!survivors.length)break;continue;}
 const tab=new Uint32Array(p*B);for(let k=0;k<p;k++)for(let x=1;x<=X;x++)if(pp[k*p+x%p])tab[k*B+((x-1)>>5)]|=1<<((x-1)%32);
 let nz=0;for(let j=0;j<N;j++){const o=j*B,v=seq[j]*B;for(let k=0;k<B;k++)if(masks[o+k]&=tab[v+k])nz++;}
 if(nz<N*B/64){survivors=[];for(let j=0;j<N;j++)for(let k=0;k<B;k++){let v=masks[j*B+k];while(v){const bit=31-Math.clz32(v&-v);survivors.push(j*X+k*32+bit);v=(v&(v-1))>>>0;}}}
 }
 if(survivors===null)throw Error('insufficient modular reduction');
 reports.push({A,seed:t.seed,e:t.e,tests:N*(X-2),survivors:survivors.map(z=>[Math.floor(z/X),z%X+1])});}return {N,X,bound,reports,cases:tracks.length*N*(X-2)};
}
function scanFiber(a,k,seeds,bound){
 const A=BigInt(a),B=BigInt(k),C=33177600n*B**3n/A**2n+311040n*B*B/A+969n*B+A,abc=[A,B,C].sort((u,v)=>u<v?-1:1);
 const sq=n=>{if(n<2n)return n;let y=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const t=(y+n/y)>>1n;if(t>=y)return y;y=t;}};
 const [u,v,w]=abc,W=u*v*w,E=u*v+v*w+w*u,S=u+v+w;
 const pts=new Map([[0n,1n]]);const add=(x,control=false)=>{if(x<=0n||pts.has(x))return;const f=(A*x+1n)*(B*x+1n)*(C*x+1n),y=sq(f);if(y*y===f)pts.set(x,y);else if(control)throw Error('seed mismatch');};
 add(288n/A,true);add(360n/A,true);for(const x of seeds)add(BigInt(x),true);
 if(320n%A===0n)add(320n/A);const d=A*B;if((C-A-B)%d===0n)add((C-A-B)/d,true);
 const start=pts.size-1;
 const ps=[5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149];
 const T=ps.map(p=>{const m=BigInt(p),R=new Uint8Array(p),z=new Uint8Array(p),ag=Number(A%m),bg=Number(B%m),cg=Number(C%m);for(let j=0;j<p;j++)R[j*j%p]=1;for(let j=0;j<p;j++)z[j]=R[(ag*j+1)*(bg*j+1)%p*((cg*j+1)%p)%p];return z;});
 const wh=5*7*11*13;const residues=[];for(let x=1;x<=wh;x++)if(T[0][x%5]&&T[1][x%7]&&T[2][x%11]&&T[3][x%13])residues.push(x);
 let hits=0;for(let base=0;base<bound;base+=wh)for(const j of residues){const x=base+j;if(x>bound)continue;let i=4;while(i<ps.length&&T[i][x%ps[i]])i++;if(i===ps.length){hits++;add(BigInt(x));}}
 const small=pts.size-1;
 for(let pass=0;pass<4;pass++){const old=[...pts.entries()];for(const [x,y] of old){for(const c of abc){const ab=W/c,Aplus=S-c,bot=ab*(c*x+1n),top=c-Aplus-ab*x;if(top>0&&top%bot===0n)add(top/bot,true);}}
 for(let i=0;i<old.length;i++)for(let j=0;j<=i;j++){const [x,y]=old[i],[z,t]=old[j];for(const sign of i===j?[1n]:[1n,-1n]){const n=i===j?3n*W*x*x+2n*E*x+S:y-sign*t,b=i===j?2n*y:x-z,bot=W*b*b,top=n*n-b*b*(E+W*(x+z));if(top>0n&&top%bot===0n)add(top/bot,true);}}
 if(old.length===pts.size)break;}
 return {A:a,k,c:String(C),start,small,end:pts.size-1,hits,points:[...pts].filter(([x])=>x>0n).map(([x,y])=>[String(x),String(y)])};}
function wordPool(model,limit){
 const A=BigInt(model.A),B=BigInt(model.k),C=BigInt(model.c),abc=[A,B,C],W=A*B*C,E=A*B+B*C+C*A,S=A+B+C,W2=W*W,e1=W*S;
 const abs=n=>n<0n?-n:n,gcd=(a,b)=>{while(b){const c=a%b;a=b;b=c;}return a;},root=n=>{if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const v=(x+n/x)>>1n;if(v>=x)return x;x=v;}};
 function norm(n,y,d){if(d<0n){d=-d;y=-y;}const g=gcd(abs(n),d*d),r=root(g);if(r*r!==g||d%r||y%(g*r))throw Error('projective denominator');return [n/g,y/(g*r),d/r];}
 function add(P,Q){if(!P)return Q;if(!Q)return P;const [p,y,d]=P,[q,t,s]=Q,dd=d*d,ss=s*s;let h=q*dd-p*ss,v=t*dd*d-y*ss*s,den,n,a,b;
 if(!h){if(v||!y)return null;h=2n*y;v=3n*p*p+2n*E*p*dd+e1*dd*dd;den=d*h;n=v*v-h*h*(2n*p+E*dd);a=h*h;b=a*h;}
 else{den=d*s*h;n=v*v-h*h*(p*ss+q*dd+E*dd*ss);a=ss*h*h;b=a*s*h;}
 return norm(n,v*(p*a-n)-y*b,den);}
 function test(P){if(!P)return;const [n,y,d]=P,bot=W*d*d;if(n>0n&&n%bot===0n)marks.add(String(n/bot));for(const c of abc){const ab=W/c,top=(2n*c-S)*bot-ab*n,den=ab*(bot+c*n);if(den&&top%den===0n&&top/den>0n)marks.add(String(top/den));}}
 const input=[0n,288n/A,360n/A,BigInt(model.points[2])],G=input.map(x=>{const f=(A*x+1n)*(B*x+1n)*(C*x+1n),y=root(f);if(y*y!==f)throw Error('invalid generator');return [W*x,W*y,1n];});const pm=G.map(P=>{const a=[null];for(let j=1;j<=limit;j++)a.push(add(a.at(-1),P));return a;});const neg=P=>P?[P[0],-P[1],P[2]]:null,marks=new Set;let words=0;
 function rec(i,left,P,active){if(i===G.length){words++;test(P);return;}rec(i+1,left,P,active);for(let j=1;j<=left;j++){rec(i+1,left-j,add(P,pm[i][j]),true);if(active)rec(i+1,left-j,add(P,neg(pm[i][j])),true);}}
 rec(0,limit,null,false);for(const z of marks){const x=BigInt(z),f=(A*x+1n)*(B*x+1n)*(C*x+1n);if(root(f)**2n!==f)throw Error('output mismatch');}
 return {A:model.A,k:model.k,limit,words,marks:[...marks].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)};}
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url),'utf8')),models=read('./rational-result.json').examples,r=read('./primitive-search-result.json');const T=[1,2,3,4,6,8,9,12,18,24,36,72].map(A=>({A,seed:'all',e:0,k0:'1',k1:'2',T:'2',C:'0'}));const box=compactHeightSearch(T,50000,4096,997),newCurve=scanFiber(1,431,['1289'],20000000),groups=models.slice(0,2).map(z=>wordPool(z,7));if(JSON.stringify({box,newCurve,groups})!==JSON.stringify(r))throw Error('primitive replay');console.log(JSON.stringify({tests:box.cases,newCurve,groups}));
