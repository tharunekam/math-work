import {readFileSync} from 'node:fs';
function rationalPellCharts(){
const gcd=(x,y)=>y?gcd(y,x%y):x,lcm=(x,y)=>x/gcd(x,y)*y,mod=(x,m)=>(x%m+m)%m;
const result=[];for(const A of [1,2,3,4,6,8,9,12,18,24,36,72]){const W=11520/A,m=lcm(lcm(W*A,4*A),1440);for(const [v0,w0] of [[13,2],[13,-2],[17,8],[17,-8]]){
const valid=[],all=[];let v=v0,w=mod(w0,m),i=0;do{const k=(w-32)/W;
 if(Number.isInteger(k)&&gcd(A,Math.abs(k))===1&&mod(v*v-1,A)===0){const regular=mod(w*w+44*w+1440,4*A)===0,raw=(w-32)%1440===0;all.push([i,regular,raw]);if(regular&&!raw)valid.push(i);}
 [v,w]=[(3*v+4*w)%m,(2*v+3*w)%m];i++;if(i>1e7)throw Error('period');}while(v!==v0||w!==mod(w0,m));if(all.length)result.push({A,v0,w0,modulus:m,period:i,valid,all});}}
return result;}
function b18Progressions(marks,tracks,N,bound){
const primes=[];for(let p=5;p<=bound;p+=2){let yes=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){yes=false;break;}if(yes)primes.push(p);}
const M=marks.length,g=Math.ceil(M/32),tail=M%32,table=primes.map(p=>{const P=BigInt(p),inv=new Uint32Array(p),sq=new Uint8Array(p);inv[1]=1;for(let t=0;t<p;t++){sq[t*t%p]=1;if(t>1)inv[t]=(p-Math.floor(p/t)*inv[p%t]%p)%p;}const a=Array.from({length:g},()=>new Uint32Array(p));
 marks.forEach((m,k)=>{const cs=m.p?.map(v=>Number((BigInt(v)%P+P)%P)),den=m.d?inv[Number(BigInt(m.d)%P)]:1;for(let b=0;b<p;b++){const raw=b*inv[9%p]%p;let h;if(m.tag==='h'){const q=(40*raw+1)%p;h=(((107*(108*q*q-1))%p)+p)%p;}else{let x=0;for(let j=cs.length-1;j>=0;j--)x=(x*raw+cs[j])%p;h=(8*x*den+1)%p;}if(sq[h])a[k>>5][b]|=1<<(k%32);}});return {p,a};});
const all=[];let cases=0;
for(const track of tracks){const mask=Array.from({length:g},()=>new Uint32Array(N).fill(0xffffffff));if(tail)mask.at(-1).fill(2**tail-1);let tests=M;marks.forEach((m,k)=>{if(m.tag===track.control){mask[k>>5].fill(0);tests--;}}); // reset per bit below
for(let j=0;j<g;j++){let bits=j===g-1&&tail?2**tail-1:0xffffffff;for(let i=j*32;i<Math.min(M,j*32+32);i++)if(marks[i].tag===track.control)bits&=~(1<<(i%32));mask[j].fill(bits);}
const skip=BigInt(track.b0)===0n||BigInt(track.b0)===8n?1:0;if(skip)for(let j=0;j<g;j++)mask[j][0]=0;cases+=(N-skip)*tests;
for(const {p,a} of table){const P=BigInt(p),mod=v=>Number((BigInt(v)%P+P)%P);let b=mod(track.b0),c=mod(track.b1),T=mod(track.T),C=mod(track.C);for(let n=0;n<N;n++){for(let j=0;j<g;j++)mask[j][n]&=a[j][b];const z=(T*c-b+C+p)%p;b=c;c=z;}}
const hits=[];for(let n=0;n<N;n++)for(let j=0;j<g;j++){let t=mask[j][n];while(t){const k=j*32+31-Math.clz32(t&-t);hits.push([n,k]);t=(t&(t-1))>>>0;}}all.push({track:track.name,tests:(N-skip)*tests,survivors:hits});}
return {primes:primes.length,primeBound:bound,indices:N,marks:M,cases,tracks:all};}
const rows=rationalPellCharts(), read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const receipt=read('./rational-result.json');if(JSON.stringify(rows)!==JSON.stringify(receipt.periods))throw Error('residue disagreement');const f=s=>{let y=1n<<BigInt(Math.ceil(s.toString(2).length/2));for(;;){const n=(y+s/y)>>1n;if(n>=y)return y;y=n;}};for(const z of receipt.examples){const a=BigInt(z.A),k=BigInt(z.k),c=33177600n*k**3n/a**2n+311040n*k*k/a+969n*k+a;if(c!==BigInt(z.c))throw Error('coefficient');for(const x of z.points.map(BigInt)){const n=(a*x+1n)*(k*x+1n)*(c*x+1n);if(f(n)**2n!==n)throw Error('square');}}
function generateMarks(points,unit,steps){
const trim=p=>{let q=[...p];while(q.length>1&&!q.at(-1))q.pop();return q},add=(p,q)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]??0n)+(q[i]??0n)));function mul(p,q){const a=Array(p.length+q.length-1).fill(0n);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)a[i+j]+=p[i]*q[j];return trim(a);}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}function f(p,d=1n){const a=trim(p),g=a.reduce((t,k)=>gcd(t,k),d);return {p:a.map(v=>v/g),d:d/g}}const sum=(a,b,s=1n)=>f(add(mul([b.d],a.p),mul([a.d*s],b.p)),a.d*b.d),prod=(a,b)=>f(mul(a.p,b.p),a.d*b.d);
const U=f(unit.ur.map(BigInt),8n),V=f(unit.vr.map(BigInt),8n),C=f([8n,970n,38880n,518400n]),two=f([2n]),four=f([4n]),j0=f([1n]);
const U2=sum(prod(two,prod(U,U)),j0,-1n),V2C=prod(four,prod(prod(V,V),C)),UV=prod(four,prod(U,V)),twice=prod(two,U2),offset=prod(two,V2C);const seen=new Set(),out=[];
for(let i=0;i<points.length;i++){const x=f(points[i].x.map(BigInt)),y=f(points[i].y.map(BigInt));for(const s of [-1,1]){let a=x,b=sum(sum(prod(U2,x),V2C),prod(UV,y),BigInt(s));for(let k=1;k<=steps;k++){const key=b.p.join(',')+'/'+b.d;if(!seen.has(key)){seen.add(key);out.push({seed:i,sign:s,step:k,p:b.p.map(String),d:String(b.d)});}const c=sum(sum(prod(twice,b),a,-1n),offset);a=b;b=c;}}}return out;}
const r=read('./representatives.json'),seeds=[{x:['0'],y:['1']},...r.points],marks=new Map();for(const o of r.points.filter(p=>p.degree>0))marks.set(o.x.join(',')+'/1',{p:o.x,d:'1',tag:o.degree===1?'line':o.degree===2?'quad':null});for(const o of generateMarks(seeds,r.unit,8)){const k=o.p.join(',')+'/'+o.d;if(!marks.has(k))marks.set(k,{p:o.p,d:o.d,tag:null});}
const s=b18Progressions([...marks.values(),{tag:"h"}],receipt.tracks,1000000,499);if(JSON.stringify(s)!==JSON.stringify(receipt.scan))throw Error('search disagreement');console.log(JSON.stringify({periods:rows.length,extraClasses:receipt.examples.length,tests:s.cases}));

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
const small=compactHeightSearch(receipt.compact.tracks,50000,4096,997);if(JSON.stringify(small)!==JSON.stringify(receipt.compact.receipt))throw Error('fixed range mismatch');console.log(JSON.stringify({smallInputTests:small.cases}));
