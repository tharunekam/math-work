function generateMarks(points,unit,steps){
const trim=p=>{let q=[...p];while(q.length>1&&!q.at(-1))q.pop();return q},add=(p,q)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]??0n)+(q[i]??0n)));function mul(p,q){const a=Array(p.length+q.length-1).fill(0n);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)a[i+j]+=p[i]*q[j];return trim(a);}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}function f(p,d=1n){const a=trim(p),g=a.reduce((t,k)=>gcd(t,k),d);return {p:a.map(v=>v/g),d:d/g}}const sum=(a,b,s=1n)=>f(add(mul([b.d],a.p),mul([a.d*s],b.p)),a.d*b.d),prod=(a,b)=>f(mul(a.p,b.p),a.d*b.d);
const U=f(unit.ur.map(BigInt),8n),V=f(unit.vr.map(BigInt),8n),C=f([8n,106n,432n,576n]),two=f([2n]),four=f([4n]),j0=f([1n]);
const U2=sum(prod(two,prod(U,U)),j0,-1n),V2C=prod(four,prod(prod(V,V),C)),UV=prod(four,prod(U,V)),twice=prod(two,U2),offset=prod(two,V2C);const seen=new Set(),out=[];
for(let i=0;i<points.length;i++){const x=f(points[i].x.map(BigInt)),y=f(points[i].y.map(BigInt));for(const s of [-1,1]){let a=x,b=sum(sum(prod(U2,x),V2C),prod(UV,y),BigInt(s));for(let k=1;k<=steps;k++){const key=b.p.join(',')+'/'+b.d;if(!seen.has(key)){seen.add(key);out.push({seed:i,sign:s,step:k,p:b.p.map(String),d:String(b.d)});}const c=sum(sum(prod(twice,b),a,-1n),offset);a=b;b=c;}}}return out;}

function scanFirst(marks,a,limit,mode=0){
 const primes=[5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149];
 const sqrt=n=>{if(n<2n)return n;let z=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const t=(z+n/z)>>1n;if(t>=z)return z;z=t;}};
 const primeData=primes.map(p=>{const sq=new Uint8Array(p),inv=[];for(let z=0;z<p;z++)sq[z*z%p]=1;for(let z=1;z<p;z++){let v=1;while(z*v%p!==1)v++;inv[z]=v;}return {p,sq,inv};});
 const wheel=5*7*11*13*17;
 return marks.map((mark,idx)=>{const poly=mark.p.map(BigInt),d=BigInt(mark.d);const tables=primeData.map(({p,sq,inv})=>{
 const P=BigInt(p),ar=Number(a%P),den=inv[Number(d%P)],cs=poly.map(c=>Number((c%P+P)%P)),v=new Uint8Array(p);
 for(let k=0;k<p;k++){const b=mode?((3*k*(16*k+mode*3))%p+p)%p:k;let x=0;for(let j=cs.length-1;j>=0;j--)x=(x*b+cs[j])%p;v[k]=sq[(ar*x*den+1)%p];}return v;
 });const residues=[];for(let k=0;k<wheel;k++)if(tables[0][k%5]&&tables[1][k%7]&&tables[2][k%11]&&tables[3][k%13]&&tables[4][k%17])residues.push(k);
 let survivors=0;const hits=[];for(let base=0;base<=limit;base+=wheel){for(const i of residues){const k=base+i;if(k<1||k>limit)continue;let j=5;for(;j<primes.length;j++)if(!tables[j][k%primes[j]])break;if(j!==primes.length)continue;survivors++;const t=BigInt(k),b=mode?3n*t*(16n*t+3n*BigInt(mode)):t,n=poly.reduceRight((v,c)=>v*b+c,0n);if(n<=0n||n%d)continue;const x=n/d,h=sqrt(a*x+1n);if(h*h!==a*x+1n)continue;const c=576n*b**3n+432n*b*b+105n*b+8n;const y=sqrt((b*x+1n)*(c*x+1n));if(y*y!==(b*x+1n)*(c*x+1n))throw Error('invalid two-factor point');hits.push({k,b:String(b),x:String(x),y:String(h*y),distinct:a!==b&&a!==c&&b!==c});}}return {idx,degree:poly.length-1,survivors,hits};});}

function commonPairOrbit(seeds,unit,count,steps,primeBound){
const coefficients=[];let u=1n,v=1n;for(let i=0;i<count;i++){[u,v]=[3n*u+2n*v,4n*u+3n*v];const a=(u*u-1n)/3n;if(6n*a+1n!==v*v||3n*a+1n!==u*u)throw Error('control');coefficients.push(a);}
const prime=[];for(let p=5;p<=primeBound;p+=2){let f=true;for(let d=3;d*d<=p;d+=2)if(!(p%d)){f=false;break;}if(f)prime.push(p);}
const evalp=(a,t,p)=>{let z=0;for(let i=a.length-1;i>=0;i--)z=(z*t+a[i])%p;return z;},mod=(v,p)=>(v%p+p)%p;
const data=prime.map(p=>{const P=BigInt(p),reduce=arr=>arr.map(c=>Number((BigInt(c)%P+P)%P)),sq=new Uint8Array(p);for(let j=0;j<p;j++)sq[j*j%p]=1;let inv8=1;while(8*inv8%p!==1)inv8++;const fac=reduce(coefficients),ok0=new Uint32Array(p),ok1=new Uint32Array(p);for(let x=0;x<p;x++)for(let i=0;i<count;i++)if(sq[(fac[i]*x+1)%p]){if(i<32)ok0[x]|=1<<i;else ok1[x]|=1<<(i-32);}return {p,inv8,fac,ok0,ok1,U:reduce(unit.ur),V:reduce(unit.vr),seeds:seeds.map(s=>[reduce(s.x),reduce(s.y)])};});
const truth=[];let cases=0;
for(let bi=0;bi<count;bi++){const b=coefficients[bi],c=576n*b**3n+432n*b*b+105n*b+8n;let zero=0,one=0;for(let a=0;a<count;a++){if(coefficients[a]===b||coefficients[a]===c)continue;if(a<32)zero|=1<<a;else one|=1<<(a-32);cases+=seeds.length*2*steps;}
const N=seeds.length*2*steps,L=new Uint32Array(N).fill(zero),H=new Uint32Array(N).fill(one);
for(const row of data){const {p,fac,inv8}=row,t=fac[bi],s=mod(8+t*(106+t*(432+t*576)),p),U=evalp(row.U,t,p)*inv8%p,V=evalp(row.V,t,p)*inv8%p,U2=mod(2*U*U-1,p),Q=4*V*V*s%p,R=4*U*V%p,d=2*U2%p,offset=2*Q%p;
let idx=0;for(const [xs,ys] of row.seeds){let x=evalp(xs,t,p),y=evalp(ys,t,p);for(const sign of [-1,1]){let a=x,w=mod(U2*x+Q+sign*R*y,p);for(let j=0;j<steps;j++){L[idx]&=row.ok0[w];H[idx]&=row.ok1[w];idx++;const z=mod(d*w-a+offset,p);a=w;w=z;}}}}
for(let n=0;n<N;n++){if(!(L[n]||H[n]))continue;for(let ai=0;ai<count;ai++)if((ai<32?L[n]:H[n])&(1<<(ai%32)))truth.push({ai,bi,seed:Math.floor(n/(2*steps)),sign:Math.floor(n/steps)%2?1:-1,step:n%steps+1});}}
return {count,steps,primeBound,primes:prime.length,cases,survivors:truth,largestCoefficient:String(coefficients.at(-1))};}

import {enumerate} from './polynomial-cover.mjs';
const r=enumerate(),seed=[{x:['0'],y:['1']},...r.points];
const lifts=generateMarks(seed,r.unit,6);
const fresh=r.points.filter(p=>[105,210,253].includes(Number(p.x[0]))).map(p=>({p:p.x,d:'1'}));
const report={fresh:scanFirst(fresh,8n,100000000),raw:scanFirst(lifts,8n,3000000),linear:[-1,1].map(mode=>scanFirst(lifts,8n,1000000,mode)),common:commonPairOrbit(seed,r.unit,60,1000,499)};
console.log(JSON.stringify(report,null,2));
