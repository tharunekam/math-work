import fs from 'node:fs';
function prime(n){for(let d=2;d*d<=n;d++)if(n%d===0)return false;return n>=2}
function gcd(a,b){while(b){[a,b]=[b,a%b]}return Math.abs(a)}
function fs(n){let p=[];for(let d=2;d<=n;d++)if(n%d===0){p.push(d);while(n%d===0)n/=d;}return p}
function pow(a,n,p){let f=1;for(;n;n=Math.floor(n/2),a=a*a%p)if(n%2)f=f*a%p;return f}
export const rows = [{"n":6,"p":7,"g":3},{"n":12,"p":13,"g":2},{"n":18,"p":19,"g":2},{"n":24,"p":73,"g":7},{"n":30,"p":151,"g":23},{"n":36,"p":109,"g":2},{"n":42,"p":127,"g":77},{"n":60,"p":181,"g":86},{"n":84,"p":337,"g":239},{"n":90,"p":271,"g":47},{"n":120,"p":601,"g":514},{"n":126,"p":379,"g":343},{"n":150,"p":1051,"g":496},{"n":168,"p":2017,"g":1257},{"n":180,"p":541,"g":8},{"n":210,"p":1471,"g":1309},{"n":252,"p":2269,"g":733},{"n":420,"p":4621,"g":2564},{"n":630,"p":10711,"g":9781},{"n":840,"p":14281,"g":2073},{"n":1050,"p":26251,"g":19672},{"n":1260,"p":35281,"g":21425}];
export function audit(){
 const orders=[];for(let n=6;n<=1260;n+=6)if([1,2,3,4,5,6].some(d=>210*d%n===0)) orders.push(n);
 if(String(orders)!==String(rows.map(r=>r.n)))throw Error('conductor table');
 const candidates=[],reduced=[],details=[];
 for(const {n,p,g} of rows){
  if(!prime(p)||pow(g,n,p)!==1||fs(n).some(q=>pow(g,n/q,p)===1))throw Error('field or root order');
  let count=0;
  for(let a=1;6*a<n;a++){
   if(gcd(a,n/6)!==1)continue;count++;
   const v=(e)=>pow(g,(e%n+n)%n,p);
   const val=(s)=>(v(s*a)-v(s*2*a)+v(s*3*a)-v(s*n/6)+2*p)%p;
   if(pow(val(1),2*n,p)===pow(val(-1),2*n,p)){
    candidates.push([n,a]);
    if(fs(n/gcd(a,n)).length>=2&&fs(n/gcd(n/6-a,n)).length>=2)reduced.push([n,a]);
   }
  }
  details.push({n,p,g,generating_sector_points:count});
 }
 return {term:'V=A-A^2+A^3-s; doubled phase V/conj(V) finite order divides 2N',test:'V^(2N)=conj(V)^(2N)',tested:details.reduce((s,r)=>s+r.generating_sector_points,0),details,candidates,reduced};
}

function arch(n,a) {
const mod=k=>(k%n+n)%n, Y=[a,mod(2*a+n/2)], Z=[...Y,3*a], S=[[],[0],[n/6],[a],Y,Z], neg=u=>u.map(k=>mod(k+n/2)), diff=(i,j)=>S[i].concat(neg(S[j]));
 const frequencies=(w,h)=> {const f=new Map; for(const x of w)for(const y of w){const j=mod(h*(x-y)),k=Math.min(j,n-j);f.set(k,(f.get(k)||0)+1)}return f};
 const levels=[[0,2],[2,1],[3,0],[4,-1],[6,-2]];
 let best;for(let h=1;h<n;h++)if(gcd(n,h)===1)for(let i=1;i<6;i++)for(let j=0;j<i;j++){let L=frequencies(diff(i,j),h),W=frequencies(diff(4,2),h),net=[],min=0;for(let k=0;2*k<=n;k++){let c=(L.get(k)||0)-(W.get(k)||0);if(!c)continue;let lower=levels.find(([v])=>12*k<=v*n)[1],upper=levels.filter(([v])=>v*n<=12*k).at(-1)[1];net.push([k,c]);min+=c*(c>0?lower:upper)}if(!best||best.min<min)best={n,a,h,i,j,net,min};}return best;
}
function weightedGrid(rows,W){
const n=60, mod=j=>(j%60+60)%60,ph=[1,7,11,13,17,19,23,29];
const g=(a,b)=>b?g(b,a%b):Math.abs(a);
const mob=d=>{let k=0;for(let p=2;p<=d;p++)if(d%p===0){if(d%(p*p)===0)return 0;k++;d/=p;}return k%2?-1:1;};
const tr=Array.from({length:60},(_,k)=>{let s=0;for(let d=1;d<=60;d++)if(60%d===0&&k%d===0)s+=d*mob(60/d);return BigInt(s);});
const sums=rows.map(([b,c,q,r,t],l)=>{const p=[[],[0],[b],[c],[0,q+30],[b,b+r+30],[c,c+t+30]],code=W[l],h=Math.floor(code/64),i=Math.floor(code/8)%8,j=code%8, nvec=(i,j)=>p[i].concat(p[j].map(k=>k+30)),B=nvec(5,r>0?3:1),A=nvec(i,j),C=Array(60).fill(0);for(const [v,m] of [[A,1],[B,-1]])for(let x of v)for(let y of v)C[mod(x-y)]+=m;return [h,C]});
let bank=Object.fromEntries(ph.map(h=>[h,tr])), rounds=[];
for(let t=0;t<=70;t++){
 const ss=sums.map(([h,C])=>C.reduce((s,c,j)=>s+BigInt(c)*bank[h][j],0n));let pos=ss.filter(v=>v>0n).length,min=ss.reduce((a,b)=>a<b?a:b);rounds.push({t,pos,min:String(min)});if(pos===rows.length)return {rounds,bank:Object.fromEntries(ph.map(h=>[h,bank[h].map(String)]))};
 for(const h of ph){let inv=ph.concat(ph.map(k=>60-k)).find(k=>(h*k)%60===1);let prev=bank[h];bank[h]=prev.map((v,j)=>2n*v+prev[mod(j+inv)]+prev[mod(j-inv)]);}
}return {rounds};}
function first30(){
const n=30, mod=x=>(x%n+n)%n, H=[1,7,11,13,17,19,23,29], R=Array.from({length:30},()=>Array(8).fill(0)); R[0][0]=1;for(let k=1;k<30;k++){const [a,b,c,d,e,f,g,h]=R[k-1];R[k]=[-h,a-h,b,c+h,d+h,e+h,f,g-h]}
function times(a,b){let out=Array(8).fill(0);for(let i=0;i<8;i++)for(let j=0;j<8;j++)for(let u=0;u<8;u++)out[u]+=a[i]*b[j]*R[i+j][u];if(out.some(c=>!Number.isSafeInteger(c)))throw Error("integer overflow");return out;}
function pv(w,h){let o=Array(8).fill(0);for(let k of w)for(let j=0;j<8;j++)o[j]+=R[mod(k*h)][j];return o;}
function norm(w){let v=R[0];for(const h of H)v=times(v,pv(w,h));if(v.slice(1).some(Boolean))throw Error('norm');return v[0];}
function tr(k){let m=mod(k),f=q=>m%q===0?q:0;return f(30)+f(5)+f(3)+f(2)-f(15)-f(10)-f(6)-f(1);}
let out=[];
for(let a=1;a<5;a++)for(let q=-4;q<=4;q++)if(q){let S=[[],[0],[5],[a],[a,a+q+15]],D=(i,j)=>S[i].concat(S[j].map(k=>k+15)),pp=[];for(let i=1;i<S.length;i++)for(let j=0;j<i;j++)pp.push({i,j,w:D(i,j),norm:norm(D(i,j))});
 let hit=null,minW=pp.filter(o=>o.norm>1||o.norm< -1),zero=pp.find(x=>x.norm===0);
 if(zero)hit={type:'same',i:zero.i,j:zero.j};
 let best=0;
 for(const W of minW)for(const P of pp)for(const v of H){
 const score=(w,f)=>w.reduce((s,x)=>s+w.reduce((v,y)=>v+f(x-y),0),0);let T=tr;
 for(let t=0;t<=1;t++){const excess=score(P.w,T)-score(W.w,T);if(excess>0&&(!hit||hit.type==='trace'&&(t<hit.t||t===hit.t&&excess>best))){best=excess;hit={type:'trace',i:P.i,j:P.j,forced:[W.i,W.j],norm:W.norm,v,t,excess};}let prev=T;T=k=>2*prev(k)+prev(k+v)+prev(k-v);}
 }
 if(!hit){const j=q<0?1:2,b=(j===1?0:5)-a, u=pp.find(p=>p.i===4&&p.j===j);if(u.norm!==1||q*b<=0||Math.abs(q)>=5||Math.abs(b)>=5)throw Error('same-sign unit rejection');hit={type:'unit-longer',i:4,j,b,q,norm:u.norm};}
 out.push({a,q,hit});
}return out;
}
export function complete(source) {
 const data=audit(),sectors=data.candidates.map(([n,a])=>arch(n,a));
 const codes=source.split('def certificates : List Nat := [')[1].split(']')[0].split(',').map(Number);
 const special=[[4,-8],[-8,4],[6,-8],[-8,6],[-4,8],[8,-4],[-6,8],[8,-6]];
 const pure=(b,q)=>b+q===0||special.some(([u,v])=>u===b&&v===q);
 const options=(a,j,k)=>Array.from({length:19},(_,q)=>q-9).filter(q=>q&&(pure(j-a,q)||pure(k-a,q)));
 const stars=[];for(let b=1;b<10;b++)for(let c=b+1;c<10;c++)for(let q of options(0,b,c))for(let r of options(b,0,c))for(let t of options(c,0,b))stars.push([b,c,q,r,t]);
 if(codes.length!==714||stars.length!==714)throw Error('strict-star coverage');
 const strict=weightedGrid(stars,codes).rounds;
 const final=sectors.map(({n,a,h,i,j})=>{
   const inv=Array.from({length:n},(_,l)=>l).find(l=>(l*h)%n===1);
   const mod=k=>(k%n+n)%n, mob=d=>fs(d).some(p=>d%(p*p)===0)?0:fs(d).length%2?-1:1;
   function trace(k){let s=0;for(let d=1;d<=n;d++)if(n%d===0&&mod(k)%d===0)s+=d*mob(n/d);return s;}
   const T=k=>2*trace(k)+trace(k+inv)+trace(k-inv);
   const S=[[],[0],[n/6],[a],[a,2*a+n/2],[a,2*a+n/2,3*a]];
   const score=(i,j)=>{const w=S[i].concat(S[j].map(x=>x+n/2));return w.flatMap(x=>w.map(y=>T(x-y))).reduce((u,v)=>u+v,0);};
   return {n,a,h,i,j,excess:score(i,j)-score(4,2)};
 });
 return {split:data,sectors,strict,first:first30(),final};
}
if(import.meta.url===new URL(process.argv[1], 'file:').href){
 const source=fs.readFileSync(new URL('AbsoluteStar.lean',import.meta.url),'utf8');
 const expected=JSON.parse(fs.readFileSync(new URL('mirror-weighted-trace.json',import.meta.url),'utf8'));
 const got=complete(source);if(JSON.stringify(got)!==JSON.stringify(expected))throw Error('exact replay mismatch');
 console.log(JSON.stringify({candidates:got.split.candidates,strict:got.strict,final:got.final}));
}
