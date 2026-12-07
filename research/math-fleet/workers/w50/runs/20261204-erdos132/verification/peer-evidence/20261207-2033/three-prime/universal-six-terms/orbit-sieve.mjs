export const detSingle=[1,2,3,4,5,6,7,8,9,10,11,12,13,14,16];
export const detMirror=[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20];
export function reducedOrders(det){
 const ps=[3,5,7,11,13,17],radicals=[],Ns=new Set;
 for(let mask=0;mask<64;mask++){const list=ps.filter((_,i)=>mask>>>i&1);
 if(list.reduce((s,p)=>s+p-2,0)>16)continue;
 const R=list.reduce((s,p)=>s*p,2);radicals.push(R);
 for(const d of det){const v=R*d;for(let k=1;k*k<=v;k++)if(v%k===0){Ns.add(k);Ns.add(v/k);}}}
 return {radicals:radicals.sort((a,b)=>a-b),orders:[...Ns].sort((a,b)=>a-b)};
}
export function factor(n){const f=[];for(let p=2;p*p<=n;p++)if(n%p===0){let v=1;while(n%p===0){v*=p;n/=p;}f.push([p,v]);}if(n>1)f.push([n,n]);return f;}
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),md=(x,m)=>(x%m+m)%m;
function bez(a,b){if(!b)return [1,0];const [x,y]=bez(b,a%b);return [y,x-Math.trunc(a/b)*y];}
export function split(L,i){let ell=1,seen=0;while(seen<=i){ell+=L;if(factor(ell).length===1&&factor(ell)[0][0]===ell)seen++;}if(ell*ell>Number.MAX_SAFE_INTEGER)throw Error('residue precision');
 const pow=(a,n)=>{let r=1;while(n){if(n%2)r=r*a%ell;a=a*a%ell;n=Math.floor(n/2);}return r;};
 const ps=factor(L);let g;for(let t=2;t<ell;t++){const z=pow(t,(ell-1)/L);if(ps.every(([p])=>pow(z,L/p)!==1)){g=z;break;}}
 if(!g)throw Error('primitive root missing');const W=[1];for(let k=1;k<L;k++)W.push(W[k-1]*g%ell);return {ell,pow,W};
}
export function scanMirrors(det,first,last,ii,jj){
 const orders=reducedOrders(det).orders,results=[],survivors=[];
 for(const n of orders.slice(first,last)){
 const pps=factor(n);if(30%n===0||pps.length<2)continue;const L=n%2?2*n:n,step=L/n,fields=[split(L,0),split(L,1)];
 const sectors=pps.map(([p,v])=>{const u=n/v,iv=md(bez(u,v)[0],v)*u,block=[];for(let j=0;j<v;j++)block.push([iv%n,j*iv%n]);for(let j=0;j<v;j+=p)block.push([j*iv%n,iv%n]);return block;});
 const nonprime=Array.from({length:n},(_,j)=>factor(n/gcd(n,j)).length>=2);let visited=0,tested=0,sieved=0;
 function test(a,c){visited++;if(!nonprime[a]||!nonprime[c]||!nonprime[md(a-c,n)]||md(a-2*c,n)===0)return;tested++;
 const X=[0,a,c],q=-X[ii],r=X[3-ii],u=2*a-X[jj],v=X[2-jj];
 for(const {ell,pow,W}of fields){
 const z=(j,h)=>W[md(j*h,n)*step],uv=h=>[md(1-z(q,h)-z(r,h),ell),md(z(a,h)-z(u,h)-z(v,h),ell)];
 function fg(h){const [f,g]=uv(h),[fb,gb]=uv(-h);return [f*gb%ell,fb*g%ell];}
 const [f,g]=fg(1);if(pow(f,L)!==pow(g,L))return;
 for(const h of [19,23,31,37,41]){if(gcd(h,L)!==1)throw Error('nonunit power');const [f1,g1]=fg(h);if(f1*pow(g,h)%ell!==g1*pow(f,h)%ell)return;}}
 sieved++;const physical=[];for(let k=1;k<n;k++)if(gcd(k,n)===1){const b1=a*k%n,c1=c*k%n;if(b1>0&&b1<c1&&6*c1<n)physical.push([b1,c1]);}
 if(physical.length)survivors.push({n,a,c,physical});
 }
 function enumerate(i,a,c){if(i===sectors.length){test(a,c);return;}for(const [x,y]of sectors[i])enumerate(i+1,(a+x)%n,(c+y)%n);}
 enumerate(0,0,0);
 if(visited!==pps.reduce((s,[p,v])=>s*(v+v/p),1))throw Error('orbit bijection');results.push({n,visited,tested,sieved});
 }return {ii,jj,results,survivors};
}