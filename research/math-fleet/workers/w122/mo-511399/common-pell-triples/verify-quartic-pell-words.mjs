function pairPolynomial() {
 const scalar=x=>[BigInt(x)], R=[0n,1n],L=[1n,1n],J=[-1n,1n];
 function trim(a){while(a.length&&!a.at(-1))a.pop();return a}
 const add=(p,q)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]??0n)+(q[i]??0n)));
 const scale=(p,c)=>trim(p.map(x=>x*BigInt(c)));
 function mul(p,q){if(!p.length||!q.length)return [];const s=Array(p.length+q.length-1).fill(0n);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)s[i+j]+=p[i]*q[j];return trim(s)}
 const sub=(p,q)=>add(p,scale(q,-1));
 function ed(e,f){const a=Array.from({length:Math.max(e.length,f.length)},(_,i)=>add(e[i]??[],f[i]??[]));while(a.length&&!a.at(-1).length)a.pop();return a}
 const es=(e,p)=>e.map(x=>mul(x,p));
 function em(e,f){const s=Array.from({length:e.length+f.length-1},()=>[]);for(let i=0;i<e.length;i++)for(let j=0;j<f.length;j++)s[i+j]=add(s[i+j],mul(e[i],f[j]));return s}
 function exact(p,q){if(!q.length)throw Error('zero polynomial');const s=[],n=q.length-1;while(p.length>=q.length){const off=p.length-q.length,l=p.at(-1);if(l%q[n])throw Error('inexact lead');const c=l/q[n];s[off]=c;for(let j=0;j<=n;j++)p[j+off]-=c*q[j];trim(p)}if(p.length)throw Error('inexact division');return trim(Array.from(s,x=>x??0n))}
 function res(e,f){const m=e.length-1,n=f.length-1,N=m+n;if(m<0||n<0)return [];if(m===0||n===0){let p=scalar(1);for(let k=0;k<(m||n);k++)p=mul(p,m===0?e[0]:f[0]);return p}const t=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>i<n?e[j-i]??[]:f[j-i+n]??[]));let prev=scalar(1);for(let i=0;i<N-1;i++){if(!t[i][i].length){let k=i+1;while(k<N&&!t[k][i].length)k++;if(k===N)return [];[t[i],t[k]]=[t[k],t[i]]}const u=t[i][i];for(let a=i+1;a<N;a++)for(let b=i+1;b<N;b++)t[a][b]=exact(sub(mul(t[a][b],u),mul(t[a][i],t[i][b])),prev);prev=u}return t[N-1][N-1]}
 return {add,sub,scale,mul,exact,res,ed,es,em};
}

function quarticPell(n){
 const {add,sub,scale,mul}=pairPolynomial();let Y=[1n],Z=[1n,1n,1n];for(let k=0;k<n;k++){const W=sub(mul([2n,0n,2n],Z),Y);Y=Z;Z=W}
 const C=[-1n,0n,1n,0n,5n,0n,4n,0n,1n],F=add([1n],mul(C,sub(mul(Y,Y),[1n])));return {Y,F}
}

function rungePoly(F){
 const {add,sub,scale,mul}=pairPolynomial();function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
 function frac(a,b=1n){let g=gcd(a,b);return [a/g,b/g]}function intSqrt(n){let a=1n<<BigInt((n.toString(2).length+1)>>1);if(!n)return 0n;for(;;){let b=(a+n/a)>>1n;if(b>=a)return a;a=b}}
 let hi=F.length-1,d=hi/2;if(d%1)throw Error('odd');const l=intSqrt(F[hi]);if(l*l!==F[hi])throw Error('irrational leading');const q=Array.from({length:d+1},()=>[0n,1n]);q[d]=[l,1n];for(let i=d-1;i>=0;i--){let a=F[d+i],b=1n;for(let j=i+1;j<d;j++){let k=d+i-j, [x,t]=q[j],[y,u]=q[k];let den=t*u;[a,b]=frac(a*den-b*x*y,b*den)}q[i]=frac(a,2n*l*b)}
 const D=q.reduce((m,[,t])=>m*t/gcd(m,t),1n),P=q.map(([x,t])=>x*(D/t)),R=sub(scale(F,D*D),mul(P,P));return {P,R,D,d}
}

function quarticLimits(n){
 const {P,R,D}=rungePoly(quarticPell(n).F);if(!R.length)return {identical:true};
 const {add,sub,scale}=pairPolynomial();function translate(a,b){let q=[];for(let i=a.length-1;i>=0;i--){const v=[a[i]];for(let j=0;j<q.length;j++){v[j]=(v[j]??0n)+b*q[j];v[j+1]=(v[j+1]??0n)+q[j]}q=v}return q}
 const list=[];for(const sign of [1,-1]){function orient(a){let b=a.map((x,i)=>i%2&&sign<0?-x:x);return b.at(-1)<0n?scale(b,-1):b}
 const p=orient(P),r=orient(R),h=sub(sub(scale(p,2),r),[1n]);function valid(x){const b=BigInt(x);return [r,h].every(a=>{const v=translate(a,b);return v[0]>0n&&v.every(x=>x>=0n)})}
 let lo=1,hi=2;while(!valid(hi)){lo=hi;hi*=2;if(!Number.isSafeInteger(hi))throw Error('bound exceeds IEEE integer precision')}
 while(hi-lo>1){const mid=Math.floor((lo+hi)/2);if(valid(mid))hi=mid;else lo=mid}list.push(hi)}
 return {n,den:String(D),positive:list[0],negative:list[1]};
}

function deltaBounds(n){const {P,R,D}=rungePoly(quarticPell(n).F);const {add,sub,mul,scale}=pairPolynomial();function shift(a,x){let q=[];for(let i=a.length-1;i>=0;i--){let w=[a[i]];for(let j=0;j<q.length;j++){w[j]=(w[j]??0n)+x*q[j];w[j+1]=(w[j+1]??0n)+q[j]}q=w}return q}
 if(R.length!==P.length-1)return null;const q= -R.at(-1)/(2n*P.at(-1));if(R.at(-1)!==-2n*q*P.at(-1)||q<1n)throw Error('noninteger coefficient '+n);
 function limits(side){let p=P.map((a,i)=>side<0&&i%2?-a:a),r=R.map((a,i)=>side<0&&i%2?-a:a);const s=r.at(-1)>0n?1n:-1n;
 const polys=[sub(mul(p,[-2n,1n]),[q]),scale(r,s)];
 for(const b of [2n,-2n]){const m=[b,1n],v=sub(sub(mul(mul(r,m),m),scale(mul(p,m),2n*s*q)),[q*q]);polys.push(scale(v,s*(b>0n?1n:-1n)))}
 function good(t){return polys.every(a=>{const y=shift(a,BigInt(t));return y[0]>0n&&y.every(k=>k>=0n)})}
 let lo=2,hi=3;while(!good(hi)){lo=hi;hi*=2;if(hi>1e8)throw Error('large proof threshold')}while(hi-lo>1){let mid=Math.floor((lo+hi)/2);if(good(mid))hi=mid;else lo=mid}return hi}
 return {n,q:q.toString(),plus:limits(1),minus:limits(-1)};
}

function intervalPellSearch(rows){
 const primes=[];for(let p=3;p<=701;p+=2)if(!primes.some(k=>p%k===0))primes.push(p);
 function nearRoot(n){let a=1n<<BigInt((n.toString(2).length+1)>>1);if(n===0n)return 0n;for(;;){const b=(a+n/a)>>1n;if(b>=a)return a;a=b}}
 function horner(p,t){let x=0n;for(let j=p.length-1;j>=0;j--)x=x*t+p[j];return x}
 function table(p,n){const ok=new Uint8Array(p),sq=new Uint8Array(p);for(let t=0;t<p;t++)sq[t*t%p]=1;let count=0;for(let t=0;t<p;t++){const v=t*t%p,c=((((((v+4)*v+5)%p*v+1)%p*v-1)%p)+p)%p,step=2*(v+1)%p;let y=1,z=(1+t+v)%p;for(let j=1;j<n;j++)[y,z]=[z,(p+step*z-y)%p];let k=(1+c*(p+z*z%p-1))%p;if(sq[k]){ok[t]=1;count++}}return {p,ok,score:count/p}}
 function pairTable(p,P,R){const Z=new Uint32Array(p),W=new Uint32Array(p);const coeff=a=>a.map(v=>(Number(v%BigInt(p))+p)%p);const c=coeff(P),b=coeff(R);for(let v=0;v<p;v++){for(let j=c.length-1;j>=0;j--)Z[v]=(Z[v]*v+c[j])%p;for(let j=b.length-1;j>=0;j--)W[v]=(W[v]*v+b[j])%p}return {p,Z,W}}
 const audit=[],hits=[];for(const row of rows){
 const {n,plus,minus}=row,q=Number(row.q);if(!Number.isSafeInteger(q)||q>2**50)throw Error('integer arithmetic bound');
 const {F}=quarticPell(n),{P,R,D}=rungePoly(F),small=Math.max(plus,minus,Number(nearRoot(BigInt(q)))+5);
 const pool=primes.map(p=>table(p,n)).sort((a,b)=>a.score-b.score||a.p-b.p);
 const first=pairTable(1009,P,R),second=pairTable(1013,P,R);
 const largeCounts=[0,0,0],smallCounts=[0,0];for(const side of [1,-1]){
 for(let t=2;t<=small;t++){smallCounts[0]++;let seen=true;for(let i=0;i<pool.length;i++){const {p,ok}=pool[i];let r=t%p;if(side<0&&r)r=p-r;if(!ok[r]){seen=false;break}}if(!seen)continue;smallCounts[1]++;const val=horner(F,BigInt(side*t)),u=nearRoot(val);if(u*u===val)hits.push([n,side*t,'small'])}
 const maxK=Math.floor(q/(small-2))+1,sign=(side>0?-1:1);
 for(let k=1;k<=maxK;k++){
 const x=Math.floor(q/k);
 for(let t=Math.max(small+1,x-1);t<=x+2;t++){largeCounts[0]++;
 let u=side*t%first.p;if(u<0)u+=first.p;const e=k%first.p;
 if((first.W[u]-(2*sign*first.Z[u]+e)*e)%first.p!==0)continue;largeCounts[1]++;
 u=side*t%second.p;if(u<0)u+=second.p;const e2=k%second.p;
 if((second.W[u]-(2*sign*second.Z[u]+e2)*e2)%second.p!==0)continue;largeCounts[2]++;
 const a=BigInt(side*t),g=BigInt(sign*k),p=horner(P,a);
 if(horner(R,a)===g*(2n*p+g)&&(p+g)%D===0n)hits.push([n,side*t,String(g)]);
 }}
 }
 audit.push({n,split:small,smallCounts,largeCounts});
 }
 return {audit,hits}
}
const bound2 = quarticLimits(2);
if(bound2.positive!==2 || bound2.negative!==2) throw Error('Index two');
let small=0,large=0,firstResidues=0,exact=0;
for(let n=3;n<=52;n++){
  const row=deltaBounds(n);
  const result=intervalPellSearch([row]);
  const audit=result.audit[0];
  if(result.hits.length)throw Error('Unexpected input '+JSON.stringify(result.hits));
  small+=audit.smallCounts[0];
  large+=audit.largeCounts[0];
  firstResidues+=audit.largeCounts[1];
  exact+=audit.largeCounts[2];
}
if(small!==156404436 || large!==625614422 || firstResidues!==629329 || exact!==656)throw Error('Replay count');
console.log({small,large,firstResidues,exact,extraInputs:0});
