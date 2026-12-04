const j=(v)=>JSON.stringify(v,(_,a)=>typeof a==='bigint'?a.toString():a);
const abs=n=>n<0n?-n:n;
function gcd(a,b){while(b)[a,b]=[b,a%b];return abs(a)}
const lcm=(a,b)=>a/gcd(a,b)*b;
function q(n,d=1n){if(!d)throw Error('zero denom');if(d<0n){n=-n;d=-d}let g=gcd(n,d);return [n/g,d/g]}
const Q=(n)=>q(BigInt(n)),add=(x,y)=>q(x[0]*y[1]+x[1]*y[0],x[1]*y[1]),neg=x=>[-x[0],x[1]],sub=(x,y)=>add(x,neg(y)),mul=(x,y)=>q(x[0]*y[0],x[1]*y[1]),div=(x,y)=>q(x[0]*y[1],x[1]*y[0]),cmp=(x,y)=>{let d=sub(x,y)[0];return d<0n?-1:d>0n?1:0},sq=x=>mul(x,x);
function isqrt(n){if(n<0n)throw Error("negative");if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}} 
const exact=n=>{if(n<0n)return null;let s=isqrt(n);return s*s===n?s:null};
function family(gmax){let a=[];for(let g=2n;g<=BigInt(gmax);g++){let R=g*g-1n;for(let d=1n;d*d<R;d++){if(R%d)continue;let e=R/d,z=[g,g+d,g+e].map(x=>x*x-1n),D=z.reduce(gcd);for(let f=1n;f<=D;f++)if(D%f===0n)a.push({g,d,e,a:f,x:z.map(i=>i/f)})}}return a}
function nodalCheck(row){let {g,d,e,a,x}=row,w=[-g,g+d,g+e],y=w.map((t,i)=>x[i]*t);if((y[1]-y[0])*(x[2]-x[0])!==(y[2]-y[0])*(x[1]-x[0]))throw Error('nodal line');if(!x.every((v,i)=>1n+a*v===w[i]*w[i]))throw Error('nodal sec');return true}
function curve(x){return [1n,x[0]+x[1]+x[2],x[0]*x[1]+x[0]*x[2]+x[1]*x[2],x[0]*x[1]*x[2]]}
function val(p,t){let y=0n;for(let i=p.length-1;i>=0;i--)y=y*t+p[i];return y}
function V(p,t){let y=Q(0);for(let i=p.length-1;i>=0;i--)y=add(mul(y,t),Q(p[i]));return y}
const der=p=>p.slice(1).map((v,i)=>v*BigInt(i+1));
function twist(x,u){let E=curve(x),e=val(E,u),F=E.map(i=>i*e),m=q(val(der(E),u),2n),h=sub(div(sub(sq(m),Q(F[2])),Q(F[3])),Q(2n*u)),k=sub(mul(m,sub(Q(u),h)),Q(e));if(cmp(sq(k),V(F,h)))throw Error('doubling');let k2=sq(k),fp=V(der(F),h),C=Q(F[3]),B=Q(F[2]);function excludes(N){let n=Q(N),U=sub(n,h),L=sub(mul(C,sq(U)),fp);return cmp(U,Q(0))>0&&cmp(L,Q(0))>0&&cmp(mul(L,U),mul(Q(2),k2))>0&&cmp(sq(L),mul(mul(Q(4),k2),add(B,mul(C,add(h,Q(2n*N))))))>0}let N=1n;while(!excludes(N)){if(N>10000n)throw Error('unbounded pilot');N*=2n}let lo=0n,hi=N;while(lo+1n<hi){let mid=(lo+hi)/2n;if(excludes(mid))hi=mid;else lo=mid}N=hi;let ans=[];for(let b=1n;b<N;b++){let y=exact(val(F,b));if(y===null)continue;let sl=[];if(cmp(Q(b),h)===0){if(k[0])sl=[div(fp,mul(Q(2),k))]}else for(let y1 of new Set([y,-y]))sl.push(div(sub(Q(y1),k),sub(Q(b),h)));for(let s of sl){let c=sub(sub(div(sub(sq(s),B),C),h),Q(b));if(c[1]===1n&&c[0]>b){if(!x.every(z=>exact((1n+b*z)*(1n+c[0]*z))!==null))throw Error('2-descent');ans.push([b,c[0]])}}}return{u,h,k,exclusiveSmaller:N,ans}}
function trim(p){while(p.length>1&&p[p.length-1]===0n)p.pop();return p}
function pa(x,y){return trim(Array.from({length:Math.max(x.length,y.length)},(_,i)=>(x[i]||0n)+(y[i]||0n)))}
const ps=(p,k)=>trim(p.map(v=>v*k));
function pm(x,y){let a=Array(x.length+y.length-1).fill(0n);for(let i=0;i<x.length;i++)for(let l=0;l<y.length;l++)a[i+l]+=x[i]*y[l];return trim(a)}
const pow=(p,n)=>{let q=[1n];while(n-->0)q=pm(q,p);return q}
function comp(p,s){let q=[0n];for(let i=p.length-1;i>=0;i--)q=pa(pm(q,s),[p[i]]);return q}
function shift(p,t){return comp(p,[t,1n])}
function choose(n,k){let d=1n;for(let i=0;i<k;i++)d=d*BigInt(n-i)/BigInt(i+1);return d}
function transform(p,lo,hi){let n=p.length-1,t=shift(p,lo),l=hi-lo,res=Array(n+1).fill(0n);for(let i=0;i<=n;i++)for(let k=i;k<=n;k++)res[k]+=t[i]*l**BigInt(i)*choose(n-i,k-i);return res}
function allint(p,min){if(p.every(v=>!v))throw Error('identity');let sign=p[p.length-1]>0n?1n:-1n,p1=ps(p,sign),N=min>1n?min:1n;while(!shift(p1,N).every(v=>v>0n))N*=2n;let ans=[];function rec(l,r){if(l>r)return;let c=transform(p,l,r);if(c.every(v=>v>0n)||c.every(v=>v<0n))return;if(r-l<8n){for(let k=l;k<=r;k++)if(val(p,k)===0n)ans.push(k);return}let m=(l+r)/2n;rec(l,m);rec(m+1n,r)}rec(min,N);return ans}
function flo(n,d){return n>=0n?n/d:-((-n+d-1n)/d)}
function tripler(x){let d=x.reduce(lcm,1n),rr=x.map(v=>d/v),F=[rr[0]*rr[1]*rr[2],rr[0]*rr[1]+rr[1]*rr[2]+rr[0]*rr[2],rr[0]+rr[1]+rr[2],1n],f=comp(F,[0n,d]),fp=comp(der(F),[0n,d]),H=pa(pm(fp,fp),ps(pm(f,[F[2],3n*d]),-4n)),h2=pm(H,H),D=ps(h2,d),N=pa(pm([0n,d],h2),pa(ps(pm(pm(f,fp),H),8n),ps(pow(f,3),64n))),B=pa(ps(N,9n),ps(pm([0n,1n],D),-1n));let alpha=q(-8n*F[2],3n*d),lb=flo(alpha[0],alpha[1])-1n,ub=-flo(-alpha[0],alpha[1])+1n,p=pa(B,ps(D,-lb)),z=pa(ps(D,ub),ps(B,-1n));let L=1n;while(!(shift(p,L).every(c=>c>0n)&&shift(z,L).every(c=>c>0n)))L*=2n;let candidates=[];for(let b=1n;b<L;b++)candidates.push(b);for(let m=lb+1n;m<ub;m++)candidates.push(...allint(pa(B,ps(D,-m)),L));let ans=[];for(let b of new Set(candidates)){let n=val(N,b),den=val(D,b);if(!den||n%den!==0n)continue;let c=n/den;if(c<=0n||c===b)continue;if(!x.every(z=>exact((1n+b*z)*(1n+c*z))!==null))throw Error('tripler');ans.push([b,c])}return{exclusivePrefix:L,lowerOpen:lb,upperOpen:ub,candidates,ans}}

function run(){let rows=family(16).map(v=>{nodalCheck(v);return{parameter:v,tripler:tripler(v.x),chords:[...new Set([0n,v.a,1n])].map(u=>twist(v.x,u))}});let control=twist([1n,3n,17n],0n);if(j(control.ans)!==j([[1n,161n]])||![1n,3n,17n].every(x=>exact(1n+1680n*x)!==null))throw Error('positive control');if(rows.length!==177||rows.reduce((n,v)=>n+v.chords.length,0)!==472||rows.flatMap(v=>v.tripler.ans.concat(...v.chords.map(t=>t.ans))).length)throw Error('scope');return{rows,control}}
if(typeof module!=='undefined' && require.main===module){let r=run();process.stdout.write(j(r)+'\n')}
