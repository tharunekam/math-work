// Independent BigInt replay, using direct homogenized evaluation and
// polynomial multiplication modulo small primes for the quartic tests.
const E=[[2n,3n],[11n,4n],[13n,4n],[17n,4n],[19n,4n],[79n,3n],[127n,3n],[1619n,3n],[7290359n,3n]];
const denom=q=>E.find(([p])=>p===q)?.[1]??2n;
const N=x=>452n*(504n*x*x+1n)**2n+52n;
const evals=d=>{let s=d*d,y=504n+s,z=452n*y*y+52n*s*s;return [1n,y,252n+s,336n+s,1008n+s,12n-d,12n+d,1008n+11n*s,z-s*s,z-3n*s*s,1008n-s,1008n+5n*s,504n-s,168n+s]};
const assert=b=>{if(!b)throw Error('failed')};
function factor(n){let a=[];for(let p=2n;p*p<=n;p++){if(n%p)continue;let e=0;while(n%p===0n){n/=p;e++}a.push([p,e])}if(n>1n)a.push([n,1]);return a}
function valuation(n,p){assert(n>0n);let k=0;for(let t=p;n%t===0n;t*=p)k++;return k}
for(const [q] of E)assert(factor(q).length===1&&factor(q)[0][0]===q&&factor(q)[0][1]===1);
const content=evals(2n).map((n,i)=>{let qs=[...new Set([...E.map(t=>t[0]),...factor(n).map(t=>t[0])])].sort((a,b)=>Number(a-b));return qs.map(q=>[Number(q),valuation(evals(denom(q))[i],q)]).filter(t=>t[1])});
const cases=[[1,1,[[8,1]]],[3,1,[[9,1]]],[52,452,[[1,2]]],[165,339,[[3,1],[4,1]]],[504,455616,[[0,2],[2,1]]],[1069,113,[[10,1],[11,1]]],[1860,1356,[[12,1],[13,1]]],[9205,791,[[5,1],[6,1],[7,1]]]];
const budgets=cases.map(([j,c,fs])=>{const m=new Map(factor(BigInt(c)).map(([q,e])=>[Number(q),e]));let t=1;for(const [i,e] of fs){t*=e+1;for(const [q,v] of content[i])m.set(q,(m.get(q)??0)+e*v)}for(const e of m.values())t*=e+1;assert(t<=j+2); // Homogenized exact identity at five rational points (degree <=4).
 for(const d of [1n,2n,3n,4n,5n]){let deg=[1,2,2,2,2,1,1,2,4,4,2,2,2,2];let s=fs.reduce((a,[i,e])=>a+deg[i]*e,0);let rhs=fs.reduce((a,[i,e])=>a*evals(d)[i]**BigInt(e),BigInt(c))*d**BigInt(4-s);assert(rhs===452n*(504n+d*d)**2n+(52n-BigInt(j))*d**4n)}return [j,t,j+2]});
assert(JSON.stringify(content.slice(0,3))==='[[],[[13,1]],[]]');
const wheel=[[2,3],[3,2],[5,1],[7,1],[11,1],[13,1],[17,1]].map(([p,e])=>{let m=BigInt(p)**BigInt(e),d=denom(BigInt(p)),x=0n;while(d*x%m!==1n)x++;let r=N(x)%m;assert(r===(p===17?15n:0n));return [Number(m),Number(x),Number(r)]});
const quartics=[[19,4,10,1],[5,3,3,3]].map(([p,a,b,j])=>{let mod=x=>((x%p)+p)%p;let lc=mod(452*504**2),mc=mod(452*1008),cc=mod(504-j);assert(lc!==0&&mod(lc*a)===mc&&mod(lc*b)===cc);let roots=0,factors=0;for(let x=0;x<p;x++)if(mod(x**4+a*x*x+b)===0)roots++;
 for(let u=0;u<p;u++)for(let v=0;v<p;v++)for(let w=0;w<p;w++){let f=[v,u,1],g=[w,mod(-u),1],h=[0,0,0,0,0];for(let i=0;i<3;i++)for(let k=0;k<3;k++)h[i+k]=mod(h[i+k]+f[i]*g[k]);if(h.join()===`${b},0,${a},0,1`)factors++}assert(!roots&&!factors);return [p,a,b,roots,factors]});
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function F(d,h){let s=d*d;return (s*h*h-1n)*(252n+s*(252n*h*h+1n))}
let wn=0n,wd=1n,wh=0;
for(let h=1n;h<16384n;h++){let n=96768n*h*h*E.reduce((a,[q,d])=>a*BigInt(valuation(F(d,h),q)+1),1n),d=N(h)+2n;assert(n<=d);if(n*wd>wn*d){wn=n;wd=d;wh=Number(h)}}
let g=gcd(wn,wd);wn/=g;wd/=g;
const logs=E.map(([q])=>{let l=0;while(2n**BigInt(l+1)<=q)l++;return l});
const bases=logs.map(l=>Math.floor(77/l)+1),next=logs.map((l,i)=>bases[i]+Math.ceil(4/l));
const prod=a=>a.reduce((x,y)=>x*BigInt(y),1n);let A14=prod(bases),rn=prod(next),rd=A14;g=gcd(rn,rd);rn/=g;rd/=g;assert(rn<3n*rd);const tail=[96768n*A14,452n*504n**2n*2n**28n];assert(tail[0]<tail[1]);assert(4*(1008+256)<72**2);assert(16*4*(252+16*(252*4+1))<2**21);
console.log(JSON.stringify({base_contents:content,budgets,wheel,quartic_tests:quartics,finite_checks:16383,worst_h:wh,worst_fraction:[Number(wn),Number(wd)],logs,A14:Number(A14),ratio:[Number(rn),Number(rd)],tail_base:tail.map(String)}));
