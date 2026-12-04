'use strict'
const abs=x=>x<0n?-x:x
const json=x=>JSON.stringify(x,(_,v)=>typeof v==='bigint'?v.toString():v)
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0?-a:a}
function inv(a,m){let x=1n,y=0n,u=a,v=m;while(v){let q=u/v;[u,v]=[v,u%v];[x,y]=[y,x-q*y]}if(u!==1n)throw Error('noninvertible');return(x%m+m)%m}
function isqrt(n){if(n<0n)throw Error('negative');if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(1){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
function exact(n){if(n<0n)return null;let x=isqrt(n);return x*x===n?x:null}
function factor(v){let m=new Map();for(let p=2n;p*p<=v;p+=p===2n?1n:2n){while(v%p===0n){m.set(p,1+(m.get(p)||0));v/=p}}if(v>1n)m.set(v,1+(m.get(v)||0));return m}
function divis(vals){let F=new Map();for(let v of vals)for(let [p,e]of factor(v))F.set(p,e+(F.get(p)||0));let a=[1n];for(let [p,e]of F){let b=[...a],z=1n;for(let k=1;k<=e;k++){z*=p;for(let x of b)a.push(x*z)}}return a}
function rational(n,d){if(d<0n){n=-n;d=-d}let g=gcd(n,d);return[n/g,d/g]}
function pairModel(x,y){let P=x*y,S=x+y,good=new Map(),allowed=0,nDiv=0;for(let s of divis([P])){if(gcd(s,S)!==1n)continue;let max=isqrt((s*s-1n)/P);for(let r=-max;r<=max;r++){if(!r||gcd(abs(r),s)!==1n||((P/s)*r+2n*S)%s)continue;let U=s*s-P*r*r,V=4n*r*s*(s+x*r)*(s+y*r);if(U<=0n||!V)continue;allowed++;let vs=divis([4n,4n,abs(r),abs(r),s,s,abs(s+x*r),abs(s+x*r),abs(s+y*r),abs(s+y*r)]),sqV=V*V;let cl=((-r*inv(((S*r+2n*s)%(s*s)+(s*s))%(s*s),s*s))%(s*s)+s*s)%(s*s);for(let d of vs){if(d*d>sqV)continue;nDiv++;let e=sqV/d,n=d+e+2n*V,den=4n*U*U;if(n<=0n||n%den)continue;let c=n/den;if(c<3n||c%(s*s)!==cl)continue;let delta=(e-d),bd=4n*U*s*s;if(delta%bd)continue;delta/=bd;let as=c*U+2n*r*s;if(as%(s*s))continue;as/=s*s;if(delta<=0n||as<=delta||(as+delta)%2n)continue;let a=(as-delta)/2n,b=(as+delta)/2n;if(a===c||b===c)continue;let fx=t=>(1n+a*t)*(1n+b*t)*(1n+c*t),h=t=>(s+r*t)*(1n+c*t);if(h(x)*h(x)!==s*s*fx(x)||h(y)*h(y)!==s*s*fx(y))throw Error('quad identity');if(h(x)%s||h(y)%s)throw Error('rational integer square');good.set([a,b,c].join(','),{a,b,c,x,y,r,s,ordinates:[h(x)/s,h(y)/s]})}}}return{good:[...good.values()],allowed,nDiv}}
function mixed(start,end){let stats={pairs:0,allowed:0,nDiv:0},models=[];for(let y=BigInt(start);y<=BigInt(end);y++)for(let x=1n;x<y;x++){let r=pairModel(x,y);stats.pairs++;stats.allowed+=r.allowed;stats.nDiv+=r.nDiv;models.push(...r.good)}return{start,end,stats,models}}
if(typeof module!=='undefined'&&require.main===module)process.stdout.write(json(mixed(Number(process.argv[2]||2),Number(process.argv[3]||16)))+'\n')
