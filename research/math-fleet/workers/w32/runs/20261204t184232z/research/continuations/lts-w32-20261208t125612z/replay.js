function replay(){
const ps=[5n,13n,17n,1009n,1013n,1021n,1000033n,1000037n,1000081n], factors=[[2n,1n],[3n,2n],[4n,1n],[28n,15n],[23n,22n],[30n,11n],[913n,408n],[991n,134n],[1000n,9n]];
const ok=(a,msg)=>{if(!a)throw Error(msg)};
const N=([x,y])=>x*x+y*y, M=([x,y],[u,v])=>[x*u-y*v,x*v+y*u], C=([x,y])=>[x,-y], minus=([x,y],[u,v])=>[x-u,y-v], dot=([x,y],[u,v])=>x*u+y*v;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
const ch=(i,w)=>((w>>i)&1)?C(factors[i]):factors[i];
const alpha=(w,mask=511)=>factors.reduce((g,_,i)=>mask&(1<<i)?M(g,ch(i,w)):g,[1n,0n]);
const product=mask=>ps.reduce((q,p,i)=>mask&(1<<i)?q*p:q,1n);
const divs=(a,b)=>{const z=M(C(a),b),d=N(a);return z[0]%d===0n&&z[1]%d===0n};
const q=product(511), prod=Array.from({length:512},(_,m)=>product(m));
for(let i=0;i<ps.length;i++){ok(N(factors[i])===ps[i],"factor");for(let d=2n;d*d<=ps[i];d++)ok(ps[i]%d!==0n,"prime")}
const scopes=[];
for(const T0 of [9,36,64]){
const T=BigInt(T0), r=Math.floor(Math.sqrt(T0)), inner=new Map();
for(let s=7;s>=0;s--)for(let y=-r;y<=r;y++)for(let x=-r;x<=r;x++){
const v=[BigInt(x),BigInt(y)]; if(N(v)===0n||N(v)>T)continue;
const z=M(alpha(s,7),v); if(z[0]>0n||z[0]===0n&&z[1]>0n)inner.set(z.join(","),{s,v});
}
const A=[],B=[];
for(let j=2;j>=0;j--)for(const {s,v} of inner.values()){
const w=s|(1<<(j+3))|(1<<(j+6)), b=M(alpha(w),v), a=C(C(b)).map(x=>-x);
B.push({b,w,v,j,n:N(b)}); A.push({b:a,w,v:v.map(x=>-x),j,n:N(a)});
}
const n=B.length,L=inner.size;
ok(new Set([...A,...B].map(x=>x.b.join(","))).size===2*n,"disjoint");
let collisionPairs=0,crossWord=0,joint=0,maxFiber=0,farCount=0,nearPalette=0,g=0n,allInj=0,checked=0;
const global=new Set();
for(const a of A){
const U=N(a.v), row=new Map(), near=new Set();
let f=0;
for(const b of B){
const d=a.n+b.n-2n*dot(a.b,b.b);
ok(d>0n,"distance");
const l=row.get(d); if(l)l.push(b);else row.set(d,[b]);
global.add(d); checked++;
if(prod[a.w^b.w]>4n*U*U*T*T)f++;
if(b.j===a.j)near.add(d);
ok(ps.slice(3,6).some(p=>d%p===0n)&&ps.slice(6,9).some(p=>d%p===0n),"blocks");
}
farCount+=f; nearPalette+=near.size; allInj+=row.size===n?1:0;
ok(f>=n-L && row.size>=f,"far bound");
for(const rowPoints of row.values()){
if(rowPoints.length<2)continue;
maxFiber=Math.max(maxFiber,rowPoints.length);
for(let i=0;i<rowPoints.length;i++)for(let j=0;j<i;j++){
const b=rowPoints[i],c=rowPoints[j];
collisionPairs++;crossWord+=b.w!==c.w?1:0;
ok(b.j===a.j&&c.j===a.j,"macro collision");
const dm=b.w^c.w,wm=(a.w^b.w)&(~dm)&511,W=prod[wm],D=prod[dm],P=gcd(D,U),E=D/P;
const J=ps.reduce((acc,p,i)=>(wm&(1<<i))&&divs(ch(i,b.w),a.v)?acc*p:acc,1n);
const R=N(minus(M(alpha(b.w,dm),b.v),M(alpha(c.w,dm),c.v)));
const F=prod[dm&(a.w^b.w)],F2=D/F;
ok(R>0n&&R%((W/J)*E)===0n&&U%(J*P)===0n,"joint product");
ok(P*N(b.v)%F===0n&&P*N(c.v)%F2===0n,"individual budgets");
ok(W<=4n*U*T&&W*F<=4n*U*U*T*T&&W*F2<=4n*U*U*T*T,"far threshold");
if(W>1n&&E>1n)joint++;
}
}
}
for(const d of global)g=gcd(g,d);
scopes.push({T:T0,n,inner:L,palette:global.size,gcd:Number(g),mixed_pairs:checked,far_unique_sum:farCount,near_palette_sum:nearPalette,collision_pairs:collisionPairs,cross_word_collision_pairs:crossWord,nontrivial_joint_checks:joint,maximum_fiber:maxFiber,injective_pins:allInj});
}
return {q:q.toString(),scopes};
}
console.log(JSON.stringify(replay(),null,2));
