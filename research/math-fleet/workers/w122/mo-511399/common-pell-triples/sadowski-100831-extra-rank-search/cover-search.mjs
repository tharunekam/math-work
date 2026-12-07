import {factorEngine} from '../origin-catalog/origin-catalog.mjs';

function baseMath(){function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}function isqrt(n){if(n<2n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let b=(a+n/a)/2n;if(b>=a)return a;a=b;}}function pm(a,e,p){let v=1n;a=(a%p+p)%p;while(e){if(e%2n)v=v*a%p;a=a*a%p;e/=2n;}return v;}function mod(a,p){return(a%p+p)%p;}return {gcd,isqrt,pm,mod};}

const {gcd,isqrt,pm,mod}=baseMath();

function splitSelmer(P,Q,engine) {
 const p=BigInt(P),q=BigInt(Q),roots=[0n,p,q],places=new Set([2n]);
 const factor=engine.factor;
 for(const v of [p,q,q-p])for(const[k]of factor(v))places.add(k);
 const primes=[...places].sort((a,b)=>a<b?-1:1),units=[-1n,...primes],n=units.length,global=[],cert=[],tors=[[p*q,-p],[p,p*(p-q)],[q,q-p]];
 function mod(x,m){x%=m;return x<0n?x+m:x;}
 function pow(a,k,m){a=mod(a,m);let v=1n;while(k){if(k%2n)v=v*a%m;a=a*a%m;k/=2n;}return v;}
 function push(basis,m){let u=m;while(u){const j=u.toString(2).length-1;if(!basis[j]){basis[j]=u;return true;}u^=basis[j];}return false;}
 function count(b){return b.filter(x=>x!==undefined).length;}
 for(const l of [0n,...primes]){
  const dim=l===0n?1:l===2n?3:2,max=l===0n?1:l===2n?3:2,local=[],witness=[],cache=new Map;
  function sign(x){if(!x)throw Error('zero loc');if(l===0n)return x<0n?1:0;let t=0;while(x%l===0n){x/=l;t^=1;}if(l===2n){const r=Number(mod(x,8n));return t+2*([0,0,0,3,0,2,0,1][r]);}const u=mod(x,l);let s=cache.get(u);if(s===undefined){s=pow(u,(l-1n)/2n,l)===1n?0:2;cache.set(u,s);}return t+s;}
  function insert(u,v,mark){if(push(local,BigInt(sign(u)+(sign(v)<<dim))))witness.push(mark);}
  for(let i=0;i<tors.length;i++)insert(...tors[i],['T',i]);if(l!==0n&&count(local)<max){
   search:for(let dPow=0;dPow<=2;dPow++){const d=l**BigInt(dPow);for(let e=0;e<=28;e++){const z=l**BigInt(e);for(let center=0;center<3;center++)for(let t=1;t<=50;t++)for(const s of [-1n,1n]){const x=roots[center]*d*d+s*BigInt(t)*z,ns=roots.map(r=>x-r*d*d);if(ns.some(u=>!u))continue;if((sign(ns[0])^sign(ns[1])^sign(ns[2]))!==0)continue;insert(ns[0],ns[1],[String(x),String(d)]);if(count(local)===max)break search;}}}
  }if(count(local)!==max)throw Error('local image '+l);
  const maps=units.map(sign);const ls=local.filter(x=>x!==undefined).map(Number);
  function par(x){let d=0;while(x){x&=x-1;d^=1;}return d;}
  for(let w=1;w<(1<<(2*dim));w++){if(ls.some(v=>par(w&v)))continue;let row=0n;for(let j=0;j<n;j++){if(par(w&maps[j]))row|=1n<<BigInt(j);if(par(w&(maps[j]<<dim)))row|=1n<<BigInt(j+n);}push(global,row);}
  cert.push({p:String(l),witness});
 }
 return {p:String(p),q:String(q),support:primes.map(String),constraints:count(global),rankUpper:2*n-count(global)-2,global:global.filter(v=>v!==undefined).map(String),localWitnesses:cert};
}



function findClasses(t,u,runSelmer,engine){const b=12n*t+7n,c=(t+1n)*b+1n,S=b*c,p=c*(b-1n),q=b*(c-1n),sol=runSelmer(p,q,engine),units=[-1n,...sol.support.map(BigInt)],n=units.length;function parity(a){let z=0n;while(a){a&=a-1n;z^=1n;}return z;}function bitclass(x){let m=x<0n?1n:0n;if(x<0n)x=-x;for(let i=1;i<n;i++){const p=units[i];while(x%p===0n){x/=p;m^=1n<<BigInt(i);}}if(isqrt(x)**2n!==x)throw Error('unsupported squareclass');return m;}function sqclass(m){return units.reduce((z,p,i)=>m>>BigInt(i)&1n?z*p:z,1n);}
 const xs=[0n,(21n*t+13n-3n*u)/2n,4n*t+1n],cols=[[p*q,-p],[p,p*(p-q)],...xs.map(x=>[S*(1n+x),S*(1n+x)-p])].map(v=>bitclass(v[0])|(bitclass(v[1])<<BigInt(n))),span=[0n];for(const z of cols)span.push(...span.map(e=>e^z));if(new Set(span).size!==32)throw Error('dependent global Kummer classes');const rows=sol.global.map(BigInt),pivs=rows.map(v=>v.toString(2).length-1),fr=Array.from({length:2*n},(_,i)=>i).filter(i=>!pivs.includes(i)),basis=fr.map(i=>{let u=1n<<BigInt(i);for(let j=0;j<rows.length;j++)if(parity(u&rows[j]))u^=1n<<BigInt(pivs[j]);return u;});const ker=[0n];for(const z of basis)ker.push(...ker.map(e=>e^z));for(const z of span)if(!ker.includes(z))throw Error('global outside kernel');const classes=ker.filter(z=>!span.includes(z)).map(z=>{let a=z&((1n<<BigInt(n))-1n),b=z>>BigInt(n);return[a,b,a^b].map(x=>String(sqclass(x)));});return{t:String(t),u:String(u),roots:['0',String(p),String(q)],rankUpper:sol.rankUpper,classes};}

function makeQuarticConic(coeff,engine,salt=0){
const abs=x=>x<0n?-x:x,mod=(n,p)=>(n%p+p)%p;function sqrtmod(n,p){n=mod(n,p);if(p===2n||!n)return n;if(pm(n,(p-1n)/2n,p)!==1n)return null;let d=p-1n,e=0;while(!(d%2n)){d/=2n;e++;}let z=2n;while(pm(z,(p-1n)/2n,p)===1n)z++;let c=pm(z,d,p),t=pm(n,d,p),x=pm(n,(d+1n)/2n,p);while(t!==1n){let j=1,v=t*t%p;while(v!==1n){v=v*v%p;j++;}const b=pm(c,1n<<BigInt(e-j-1),p);c=b*b%p;x=x*b%p;t=t*c%p;e=j;}return x;}
const c=[],num=[1n,1n,1n],den=[],pr=new Set;for(const a of coeff){let sf=a<0n?-1n:1n,m=1n;for(const[p,k]of engine.factor(abs(a))){pr.add(p);m*=p**BigInt(Math.floor(k/2));if(k%2)sf*=p;}c.push(sf);den.push(m);}for(const p of pr){const h=[0,1,2].filter(i=>c[i]%p===0n);if(h.length===3)for(let i=0;i<3;i++)c[i]/=p;else if(h.length===2){const k=3-h[0]-h[1];c[h[0]]/=p;c[h[1]]/=p;c[k]*=p;num[k]*=p;}}
const w=c.map(abs),dot=(x,y)=>x.reduce((s,a,i)=>s+a*y[i]*w[i],0n),nearest=(a,b)=>a<0n?-((-a+b/2n)/b):(a+b/2n)/b;function reduce(B){for(let k=0;k<150;k++){B.sort((a,b)=>dot(a,a)<dot(b,b)?-1:1);let ch=0;for(let i=1;i<3;i++)for(let j=i-1;j>=0;j--){let t=nearest(dot(B[i],B[j]),dot(B[j],B[j]));if(!t)continue;let z=B[i].map((a,k)=>a-t*B[j][k]);if(dot(z,z)<dot(B[i],B[i])){ch++;B[i]=z;}}if(!ch)break;}return B;}
const cs=[];for(let i=0;i<3;i++)for(const[p]of engine.factor(abs(c[i]))){const j=(i+1)%3,k=(i+2)%3,z=sqrtmod(-c[k]*pm(c[j],p-2n,p),p);if(z===null)return null;cs.push([p,j,k,z]);}
for(let at=0;at<16;at++){let B=[[1n,0n,0n],[0n,1n,0n],[0n,0n,1n]],seed=(salt+19)*911+(at+1)*167;for(const[p,j,k,z0]of cs){seed=(Math.imul(seed,1664525)+1013904223)>>>0;const z=seed%65537%2?z0:mod(-z0,p),v=B.map(w=>mod(w[j]-z*w[k],p)),i=v.findIndex(e=>e!==0n),I=pm(v[i],p-2n,p),base=B[i];B=B.map((row,e)=>e===i?row.map(x=>x*p):row.map((x,k)=>x-mod(v[e]*I,p)*base[k]));B=reduce(B);}B=reduce(B);for(let s=1;s<=4;s++)for(let i=0;i<=s;i++)for(let j=-s;j<=s;j++)for(let k=-s;k<=s;k++){if(Math.max(i,Math.abs(j),Math.abs(k))!==s)continue;const x=[0,1,2].map(h=>BigInt(i)*B[0][h]+BigInt(j)*B[1][h]+BigInt(k)*B[2][h]);if(x.some(z=>!z)||x.reduce((s,z,i)=>s+c[i]*z*z,0n))continue;const a=den.reduce((x,y)=>x/gcd(x,y)*y,1n),v=x.map((z,i)=>z*num[i]*a/den[i]),g=v.reduce(gcd),pt=v.map(z=>abs(z/g));if(pt.reduce((s,z,i)=>s+coeff[i]*z*z,0n))throw Error('invalid conic point');return pt;}}
return null;}

function makeQuartic(row,names,ij,point,eng){const rt=row.roots.map(BigInt),d=names.map(BigInt),[i,j]=ij,k=3-i-j,[u,v,w]=point,A=d[i],B=-d[j],U=[B*u,-2n*B*v,-A*u],W=[w*B,0n,w*A];function sq(c){const [a,b,e]=c;return[a*a,2n*a*b,2n*a*e+b*b,2n*b*e,e*e];}let us=sq(U),ws=sq(W),F=us.map((y,r)=>d[k]*(d[i]*y+(rt[i]-rt[k])*ws[r])),g=F.reduce(gcd);let scale=1n;for(const[p,e]of eng.factor(g))scale*=p**BigInt(Math.floor(e/2));return{names,ij,point:point.map(String),roots:row.roots,U:U.map(String),W:W.map(String),quartic:F.map(x=>String(x/(scale*scale)))};}

function minQuartic(row,eng){
const Z=BigInt;function inv(a,p){return pm(a,p-2n,p);}function trim(a){while(a.length&&!a.at(-1))a.pop();return a;}function rem(a,b,p){a=a.slice();let c=inv(b.at(-1),p);while(a.length>=b.length){const h=a.length-b.length,v=a.at(-1)*c%p;for(let j=0;j<b.length;j++)a[j+h]=mod(a[j+h]-v*b[j],p);trim(a);}return a;}function pgcd(a,b,p){while(b.length)[a,b]=[b,rem(a,b,p)];return a.length?a.map(x=>x*inv(a.at(-1),p)%p):[];}function powpoly(a,n,f,p){function mul(x,y){let z=Array(x.length+y.length).fill(0n);for(let i=0;i<x.length;i++)for(let j=0;j<y.length;j++)z[i+j]=mod(z[i+j]+x[i]*y[j],p);return rem(trim(z),f,p);}let v=[1n];while(n){if(n%2n)v=mul(v,a);a=mul(a,a);n/=2n;}return v;}
function roots(F,p){const g=F.reduce(gcd),f=trim(F.map(x=>mod(x/g,p))),ans=f.length<5?[null]:[];if(f.length<2)return ans;if(p<=1000n){for(let a=0n;a<p;a++)if(!f.reduceRight((v,c)=>(v*a+c)%p,0n))ans.push(a);return ans;}let a=powpoly([0n,1n],p,f,p);while(a.length<2)a.push(0n);a[1]=mod(a[1]-1n,p);const h=pgcd(f,trim(a),p);function factor(f){if(f.length<2)return;if(f.length===2){ans.push(mod(-f[0]*inv(f[1],p),p));return;}for(let r=0n;;r++){let h=powpoly([r,1n],(p-1n)/2n,f,p);if(!h.length)h.push(0n);h[0]=mod(h[0]-1n,p);const g=pgcd(f,trim(h),p);if(g.length<2||g.length===f.length)continue;let z=f.slice(),t=Array(f.length-g.length+1).fill(0n);for(let j=t.length-1;j>=0;j--){t[j]=z[j+g.length-1];for(let k=0;k<g.length;k++)z[j+k]=mod(z[j+k]-t[j]*g[k],p);}factor(g);factor(t);return;}}factor(h);return ans;}
function trans(a,p,r){if(r===null)return a.map((x,k)=>x*p**Z(a.length-1-k));const d=a.length-1,z=Array(d+1).fill(0n);for(let i=0;i<=d;i++){let b=1n;for(let j=0;j<=i;j++){z[j]+=a[i]*b*r**Z(i-j)*p**Z(j);if(i>j)b=b*Z(i-j)/Z(j+1);}}return z;}
function level(f){const [a,b,c,d,e]=f,[,p,q]=row.roots.map(Z);const z=(12n*a*e-3n*b*d+c*c)/(p*p+q*q-p*q);const t=isqrt(isqrt(z));if(t**4n!==z)throw Error('level');return t;}
let S=[row.quartic,row.U,row.W].map(a=>a.map(Z)),l=level(S[0]),ops=[];for(const [p]of eng.factor(l)){for(let i=0;i<12&&l%p===0n;i++){let todo=[{S,route:[]}],best=null;const seen=new Set;for(let j=0;j<3&&!best;j++){let next=[];for(const a of todo){for(let r of roots(a.S[0],p)){if(r!==null&&r>p/2n)r-=p;const [f,u,w]=a.S.map(x=>trans(x,p,r)),g=f.reduce(gcd);let e=0;for(let h=g;h%p===0n;h/=p)e++;if(e<2)continue;const k=Math.floor(e/2),v=u.concat(w).reduce(gcd),b=[f.map(t=>t/p**Z(2*k)),u.map(t=>t/v),w.map(t=>t/v)],route=a.route.concat([[String(p),r===null?'i':String(r)]]);if(k>1){best={S:b,route};break;}const id=b[0].join(',');if(!seen.has(id)){seen.add(id);next.push({S:b,route});}}if(best)break;}todo=next;}if(!best)break;S=best.S;ops.push(...best.route);l=level(S[0]);}}
const norm=f=>f.reduce((v,x,i)=>v+[12n,3n,2n,3n,12n][i]*x*x,0n);function shear(f){const v0=norm(f);let best={r:0n,v:v0};function measure(r){let n=norm(trans(f,1n,r));if(n<best.v)best={r,v:n};return n;}for(const s of [-1n,1n]){let r=1n,o=v0;while(true){let v=measure(s*r);if(v>=o)break;o=v;r*=2n;}let a=r/4n,b=r;while(b-a>6n){let v=(2n*a+b)/3n,w=(a+2n*b)/3n;if(measure(s*v)<measure(s*w))b=w;else a=v;}for(let c=a;c<=b;c++)measure(s*c);}return best;}
for(let k=0;k<512;k++){const a=shear(S[0]),b=shear(S[0].slice().reverse());if(!a.r&&!b.r)break;const rev=b.v<a.v,r=rev?b.r:a.r;if(rev)S=S.map(x=>x.slice().reverse());S=S.map(x=>trans(x,1n,r));ops.push([rev?'swap-shear':'shear',String(r)]);if(k===511)throw Error('reduce');}
return{...row,quartic:S[0].map(String),U:S[1].map(String),W:S[2].map(String),level:String(l),ops};}

function searchQuartic(row,S,T,t0=1){
const pr=[64,27,25,49,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211];
const F=row.quartic.map(BigInt),U=row.U.map(BigInt),W=row.W.map(BigInt),d=row.names.map(BigInt),rt=row.roots.map(BigInt),i=row.ij[0],modn=(x,p)=>(x%p+p)%p;const tables=pr.map(p=>{const q=p===64?2:p===27?3:p===25?5:p===49?7:p,a=F.map(x=>Number(mod(x,BigInt(p)))),sq=new Uint8Array(p),tab=new Uint32Array(p*p),possible=new Uint8Array(p);for(let j=0;j<p;j++)sq[j*j%p]=1;let nGood=0;for(let t=0;t<p;t++){const b=a.map((x,j)=>{for(let k=j;k<4;k++)x=x*t%p;return x;}),v=new Uint8Array(p);let count=0;for(let s=0;s<p;s++){let z=((((b[4]*s+b[3])*s+b[2])*s+b[1])%p*s+b[0])%p;v[s]=sq[z]&&(s%q||t%q)?1:0;count+=v[s];}nGood+=count;possible[t]=!!count;let word=0;for(let j=31;j>=0;j--)word=word*2+v[j%p];for(let j=0;j<p;j++){tab[t*p+j]=word>>>0;word=(word>>>1)+(v[(j+32)%p]?2147483648:0);}}return{p,tab,possible,density:nGood/(p*p)};}).sort((a,b)=>a.density-b.density);
const blocks=Math.ceil((2*S+1)/32),live=new Int32Array(blocks),flags=new Uint32Array(blocks),start=tables.map(({p})=>{const a=new Uint16Array(blocks);let s=modn(-S,p);for(let j=0;j<blocks;j++){a[j]=s;s=(s+32)%p;}return a;});let denoms=0,exact=0,survivors=0,found=[];for(let t=t0;t<=T;t++){if(tables.some(f=>!f.possible[t%f.p]))continue;denoms++;for(let k=0;k<blocks;k++){live[k]=k;flags[k]=0xffffffff;}let len=blocks;for(let z=0;z<tables.length&&len;z++){const f=tables[z],base=t%f.p*f.p,a=start[z];let next=0;for(let j=0;j<len;j++){const k=live[j],x=flags[k]&f.tab[base+a[k]];if(x){flags[k]=x;live[next++]=k;}}len=next;}
for(let j=0;j<len;j++){const k=live[j];let bits=flags[k];while(bits){const b=bits&(-bits),s=-S+32*k+31-Math.clz32(b);bits=(bits^b)>>>0;if(s>S)continue;survivors++;let a=Math.abs(s),m=t;while(m)[a,m]=[m,a%m];if(a!==1)continue;const u=BigInt(s),v=BigInt(t),y2=F.reduce((n,z,k)=>n+z*u**BigInt(k)*v**BigInt(4-k),0n);if(y2<0n)continue;exact++;if(isqrt(y2)**2n!==y2)continue;const ev=f=>f[0]*v*v+f[1]*u*v+f[2]*u*u,X=ev(U),Z=ev(W);if(!Z)continue;let N=rt[i]*Z*Z+d[i]*X*X,D=Z*Z,g=gcd(N,D);N/=g;D/=g;const cc=rt.reduce((n,q)=>n*(N-q*D),1n);if(cc<0n||isqrt(cc)**2n!==cc||isqrt(D)**2n!==D)throw Error('bad lift');found.push({s,t,point:[N,isqrt(cc),isqrt(D)].map(String)});}}}return{denoms,survivors,exact,found};}
export function replay(t,u,indices,pairs,height,control=false){
 const engine=factorEngine(),field=findClasses(BigInt(t),BigInt(u),splitSelmer,engine),rows=[];
 for(const i of indices)for(const j of pairs){
  const ij=[[0,1],[0,2],[1,2]][j],[a,b]=ij,roots=field.roots.map(BigInt),d=field.classes[i].map(BigInt);
  const pt=makeQuarticConic([d[a],-d[b],roots[a]-roots[b]],engine,control?i:3*i+j);
  if(!pt)throw Error('missing conic point');
  const model=minQuartic(makeQuartic(field,field.classes[i],ij,pt,engine),engine);
  rows.push({classIndex:i,projection:ij,model,search:searchQuartic(model,height,height)});
 }
 return {parameter:[t,u].map(String),rankUpper:field.rankUpper,height,rows};
}
