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



function quarticVerification(){
 const trim=a=>{while(a.length&&!a[a.length-1])a.pop();return a};
 const scale=(a,k)=>trim(a.map(x=>x*k)), add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]??0n)+(b[i]??0n))),sub=(a,b)=>add(a,scale(b,-1n));
 function mul(a,b){if(!a.length||!b.length)return [];let r=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]+=a[i]*b[j];return trim(r)}
 const sq=a=>mul(a,a);
 function divrem(a,b){let q=[];a=a.slice();while(a.length>=b.length){let n=a.length-b.length;if(a.at(-1)%b.at(-1))throw Error('Nonintegral quotient');q[n]=a.at(-1)/b.at(-1);a=sub(a,Array(n).fill(0n).concat(scale(b,q[n])))}return [Array.from(q,x=>x??0n),a]}
 function exact(a,b){const [q,r]=divrem(a,b);if(r.length)throw Error('Inexact division');return q}
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
 function primitive(a){if(!a.length)return a;let g=a.reduce(gcd,0n);if(a.at(-1)<0n)g=-g;return a.map(x=>x/g)}
 function pgcd(a,b){a=primitive(a);b=primitive(b);while(b.length){while(a.length>=b.length){const d=a.length-b.length;a=primitive(sub(scale(a,b.at(-1)),Array(d).fill(0n).concat(scale(b,a.at(-1)))))}[a,b]=[b,a]}return a}
 function oddPart(a){let g=pgcd(a,a.slice(1).map((v,i)=>v*BigInt(i+1))),w=exact(primitive(a),g),z=[1n],j=1;while(w.length>1){let h=pgcd(w,g);if(j%2)z=mul(z,exact(w,h));w=h;g=exact(g,h);j++}return primitive(z)}
 const one=[1n],B=[2n,0n,1n],D=[1n,0n,1n],T=[0n,1n,0n,1n],J=sub(sq(T),one),Q=add(sub(sq(B),B),one),G=add(sub(sq(B),scale(B,3n)),one),blocks=[D,[1n,2n,1n,1n],[-1n,2n,-1n,1n]],C=blocks.reduce(mul,one);
 const S=[one,mul(B,Q),mul(mul(B,J),G),mul(mul(J,Q),G)];
 // Substitution proves each square congruence. Independent signs below prove exhaustion.
 function solveCRT(rs){const mat=[];for(let k=0;k<3;k++){const mod=blocks[k];const cols=Array.from({length:8},(_,i)=>divrem(Array(i).fill(0n).concat([1n]),mod)[1]);for(let j=0;j<mod.length-1;j++)mat.push(cols.map(c=>c[j]??0n).concat([rs[k][j]??0n]))}
 let prev=1n;for(let i=0;i<7;i++){if(!mat[i][i]){let j=i+1;while(j<8&&!mat[j][i])j++;if(j===8)throw Error('singular');[mat[i],mat[j]]=[mat[j],mat[i]]}const a=mat[i][i];for(let j=i+1;j<8;j++)for(let k=8;k>i;k--){const v=a*mat[j][k]-mat[j][i]*mat[i][k];if(v%prev)throw Error('nonexact elimination');mat[j][k]=v/prev}prev=a}const sol=Array(8).fill(0n);for(let i=7;i>=0;i--){let v=mat[i][8];for(let j=i+1;j<8;j++)v-=mat[i][j]*sol[j];if(v%mat[i][i])throw Error('nonintegral solution');sol[i]=v/mat[i][i]}return trim(sol)}
 const mods=blocks.slice(1);
 function inverse(a,m){const n=m.length-1; // Multiplication in the cubic quotient
 const cols=Array.from({length:n},(_,i)=>divrem(Array(i).fill(0n).concat(a),m)[1]);const [a0,b,c]=cols;
 const A=a0[0]??0n,D0=a0[1]??0n,G0=a0[2]??0n,B0=b[0]??0n,E=b[1]??0n,H=b[2]??0n,C0=c[0]??0n,F=c[1]??0n,I=c[2]??0n;
 const determinant=A*(E*I-F*H)-B0*(D0*I-F*G0)+C0*(D0*H-E*G0);
 return trim([E*I-F*H,F*G0-D0*I,D0*H-E*G0].map(x=>{if(x%determinant)throw Error('nonintegral unit');return x/determinant}))}
 const solutions=[],degrees=[],individual=[];for(let i=0;i<4;i++){const ur=sub(sq(B),B);const pos=mods.map(m=>i===0||i===3?one:i===1?inverse(ur,m):divrem(mul(Q,inverse(ur,m)),m)[1]);const hs=[];for(let j=0;j<4;j++){const R=solveCRT([one,...pos.map((v,k)=>scale(v,(j>>k)&1?-1n:1n))]);if(R.length>8)throw Error('Degree');const H=exact(sub(mul(S[i],sq(R)),one),C);hs.push(H.length-1);individual.push({i,j,H:H.map(String),Z:R.map(String),S:S[i].map(String),F:mul(mul(add(one,H),add(one,mul(B,H))),S[i]).map(String)});if(H.length<=7)solutions.push(H.map(String).join(','))}degrees.push(hs)}
 const trials=[];for(let j of [0,1,3]){let twiceN;if(j===0)twiceN=mul(mul([0n,0n,1n],D),sq(sub(one,scale(B,2n))));else twiceN=mul(mul([0n,0n,1n],D),j===1?Q:G);const h=exact(sub(twiceN,[2n]),B);const F=[one,B,C].map(x=>add([2n],mul(x,h))).reduce(mul);trials.push([j,oddPart(F).length-1])}
 const aux=scale(mul(B,sub(B,[2n])),4n),auxOdd=oddPart([one,B,C].map(x=>add(one,mul(x,aux))).reduce(mul)).length-1;
 return {degrees,solutions,trials,auxOdd,individual}
}

function rungePoly(F){
 const {add,sub,scale,mul}=pairPolynomial();function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
 function frac(a,b=1n){let g=gcd(a,b);return [a/g,b/g]}function intSqrt(n){let a=1n<<BigInt((n.toString(2).length+1)>>1);if(!n)return 0n;for(;;){let b=(a+n/a)>>1n;if(b>=a)return a;a=b}}
 let hi=F.length-1,d=hi/2;if(d%1)throw Error('odd');const l=intSqrt(F[hi]);if(l*l!==F[hi])throw Error('irrational leading');const q=Array.from({length:d+1},()=>[0n,1n]);q[d]=[l,1n];for(let i=d-1;i>=0;i--){let a=F[d+i],b=1n;for(let j=i+1;j<d;j++){let k=d+i-j, [x,t]=q[j],[y,u]=q[k];let den=t*u;[a,b]=frac(a*den-b*x*y,b*den)}q[i]=frac(a,2n*l*b)}
 const D=q.reduce((m,[,t])=>m*t/gcd(m,t),1n),P=q.map(([x,t])=>x*(D/t)),R=sub(scale(F,D*D),mul(P,P));return {P,R,D,d}
}

function quarticLimits(src){
 const {P,R,D}=rungePoly(src);if(!R.length)return {identical:true};
 const {add,sub,scale}=pairPolynomial();function translate(a,b){let q=[];for(let i=a.length-1;i>=0;i--){const v=[a[i]];for(let j=0;j<q.length;j++){v[j]=(v[j]??0n)+b*q[j];v[j+1]=(v[j+1]??0n)+q[j]}q=v}return q}
 const list=[];for(const sign of [1,-1]){function orient(a){let b=a.map((x,i)=>i%2&&sign<0?-x:x);return b.at(-1)<0n?scale(b,-1):b}
 const p=orient(P),r=orient(R),h=sub(sub(scale(p,2),r),[1n]);function valid(x){const b=BigInt(x);return [r,h].every(a=>{const v=translate(a,b);return v[0]>0n&&v.every(x=>x>=0n)})}
 let lo=1,hi=2;while(!valid(hi)){lo=hi;hi*=2;if(!Number.isSafeInteger(hi))throw Error('bound exceeds IEEE integer precision')}
 while(hi-lo>1){const mid=Math.floor((lo+hi)/2);if(valid(mid))hi=mid;else lo=mid}list.push(hi)}
 return {den:String(D),positive:list[0],negative:list[1]};
}



function eighthDegreeTimes(items){const {em,ed,scale,res}=pairPolynomial();
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
 function prim(p){while(p.length&&!p.at(-1))p.pop();if(!p.length)return p;let z=p.reduce(gcd,0n);if(p.at(-1)<0n)z=-z;return p.map(a=>a/z)}
 function pgcd(p,q){p=prim(p);q=prim(q);while(q.length){while(p.length>=q.length){let sh=p.length-q.length,a=p.at(-1),b=q.at(-1);p=prim(p.map((v,i)=>v*b-(i<sh?0n:a*q[i-sh])))}[p,q]=[q,p]}return p}
 const c=[-1n,0n,1n,0n,5n,0n,4n,0n,1n];const out=[];for(const item of items){if(item.i)continue;const h0=item.H.map(BigInt),z=item.Z.map(BigInt),ht=c.map((v,i)=>{let k=[h0[i]??0n,2n*(z[i]??0n),v];while(k.length&&!k.at(-1))k.pop();return k});const M=ed([[1n]],ht),N=ed([[1n]],em([[2n],[],[1n]],ht));const ds=[M,N].map(a=>res(a,a.slice(1).map((w,i)=>scale(w,i+1))));let g=pgcd(...ds),zero=0;while(g.length>1&&!g[0]){g.shift();zero++}out.push([item.j,ds.map(t=>t.length-1),zero,g.map(String)]);}return out}

function scanFinite(f,lo,hi){
 const primes=[];for(let d=3;d<=433;d+=2)if(!primes.some(p=>d%p===0))primes.push(d);
 let tabs=primes.map(p=>{let bins=new Uint8Array(p),squares=new Uint8Array(p),a=f.map(x=>Number((x%BigInt(p)+BigInt(p))%BigInt(p))),ct=0;for(let v=0;v<p;v++)squares[v*v%p]=1;for(let v=0;v<p;v++){let y=0;for(let i=a.length-1;i>=0;i--)y=(y*v+a[i])%p;if(squares[y]){bins[v]=1;ct++}}return {p,bins,rate:ct/p}}).sort((a,b)=>a.rate-b.rate);
 let survivors=0,hits=[];function sq(n){if(n<0n)return false;if(n<2n)return true;let v=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const z=(v+n/v)>>1n;if(z>=v)return v*v===n;v=z}}
 for(let t=lo;t<=hi;t++){if(Math.abs(t)<2)continue;let ok=true;for(const {p,bins} of tabs){let v=t%p;if(v<0)v+=p;if(!bins[v]){ok=false;break}}if(ok){survivors++;let z=f.reduceRight((v,c)=>v*BigInt(t)+c,0n);if(sq(z))hits.push(t)}}return {lo,hi,survivors,hits};
}

const items=quarticVerification().individual;
const eighth=eighthDegreeTimes(items);
if(JSON.stringify(eighth)!==JSON.stringify([[0,[30,38],16,['1']],[1,[30,38],14,['1']],[2,[30,38],14,['1']],[3,[30,38],12,['1']]]))throw Error('Eighth-order resultants');
let cases=0,nonzero=0,identities=0;const bounds=[];
for(const row of items){const F=row.F.map(BigInt),limit=quarticLimits(F);
 if(limit.identical){identities++;continue}
 const result=scanFinite(F,2,limit.positive-1);
 if(result.hits.length)throw Error('Exceptional integral parameter');
 cases+=Math.max(0,result.hi-result.lo+1);
 nonzero+=result.survivors;bounds.push([row.i,row.j,limit.positive]);
}
if(identities!==5||nonzero!==0||cases!==29813072)throw Error('Enumeration count');
console.log({eighth,bounds,cases,nonzero,identities});