'use strict';
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
function Q(n,d=1n){if(d<0n){n=-n;d=-d;}const t=gcd(n,d);return[n/t,d/t];}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);
function circle(x){let [n,d]=x,states=new Map(),bits=[];while(!states.has(n)){states.set(n,bits.length);let c=n&1n;bits.push(Number(c));n=(n-c*d)/2n;}let p=states.get(n),pre=bits.slice(0,p),body=bits.slice(p);return {pre,body,ones:body.reduce((a,b)=>a+b,0),len:body.length};}
function Sigma(x){const {pre,body}=circle(x),poly=a=>a.reduceRight((x,b)=>4n*x+BigInt(b),0n);return add(Q(poly(pre)),Q(4n**BigInt(pre.length)*poly(body),1n-4n**BigInt(body.length)));}
function F(x){return add(add(mul(Q(-3n),mul(x,x)),mul(Q(-6n),Sigma(x))),Sigma(mul(Q(3n),x)));}
function inv(a,t){let z=1n;for(let l=1;l<t;l*=2)z=BigInt.asUintN(Math.min(t,2*l),z*(2n-a*z));return z;}
function power(x,t){return BigInt.asUintN(t,x[0]*inv(x[1],t));}
function pc(x){let n=0;while(x){x&=x-1n;n++;}return n;}
function geometry(){
let z=[0,0,0,0],one=[0,0,0,1],x=[1,0,0,0],y=[0,1,0,0],v=[0,0,1,0],add=(a,b)=>a.map((c,i)=>c+b[i]),G=(a,b)=>b?G(b,a%b):Math.abs(a),vars=[z,x,y,v],E=[z,one,x,y,v,add(x,x),add(y,y),add(v,v),add(x,y),add(x,v),add(y,v)],hmap=new Map();
for(let i=0;i<E.length;i++)for(let j=0;j<i;j++){let row=E[i].map((v,k)=>v-E[j][k]);if(!row.slice(0,3).some(x=>x))continue;let g=row.reduce(G,0),sign=Math.sign(row.find(x=>x));row=row.map(x=>x/g*sign);hmap.set(row.join(','),row);}
const planes=[...hmap.values()],det=(a,b,c)=>a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]),vert=new Map();
for(let i=0;i<planes.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){let a=[planes[i],planes[j],planes[k]],col=n=>a.map(r=>r[n]),X=col(0),Y=col(1),Z=col(2),C=col(3).map(v=>-v),D=det(X,Y,Z);if(!D)continue;let pt=[det(C,Y,Z),det(X,C,Z),det(X,Y,C),D].map(x=>x*Math.sign(D)),g=pt.reduce(G,0);pt=pt.map(x=>x/g);if(pt[0]<0||pt[1]<pt[0]||pt[2]<pt[1]||pt[3]<pt[2])continue;vert.set(pt.join(','),pt);}
let patterns=new Map(),states=[],geom=[];
for(let p of vert.values()){let axis=[0,...p.slice(0,3)],events=[0,p[3],...axis,...axis.flatMap((v,i)=>axis.slice(i).map(u=>u+v))],b=[...new Set(events.filter(e=>e<=p[3]))].sort((a,b)=>a-b),cells=[];for(let j=0;j+1<b.length;j++){let l=b[j],k=axis.filter(v=>v<=l).length,r=axis.filter(v=>2*v<=l).length,cut=axis.slice(r,k).map(v=>axis.slice(0,r).filter(u=>u+v<=l).length),sig=[k,r,...cut].join(',');if(!patterns.has(sig)){patterns.set(sig,states.length);states.push([k,r,cut]);}cells.push([patterns.get(sig),b[j+1]-l]);}geom.push([p[3],cells]);}return {planes:planes.length,geom,states};}
function run(){let ds=[],tab=[];
for(let v=0;v<147;v++){let q=Q(-BigInt(v||147),21n),f=F(q),a=circle(q),b=circle(mul(Q(3n),q));ds.push(84*b.ones/b.len-84*a.ones/a.len);let r=[];for(let j=0;j<147;j++){let a=add(f,Q(BigInt(j),147n)),c=circle(a);if(a[1]===1n&&(v%21!==0||j!==49)||a[1]!==1n&&6*c.ones<c.len)throw Error('phase');r.push(a[1]===1n?84:84*c.ones/c.len);}tab.push(r);}
const C=(x,d)=>Math.max(0,3*(2*x+d)+Math.min(0,x+d)),{planes,geom,states}=geometry(),D=168*840*65536,inf=2**48,pw=[];for(let z=1;!pw.includes(z);z=2*z%147)pw.push(z);let mem=Array(147).fill(inf),p=[1,0,0,0],U=[0,1,0,0,0],co=new Int16Array(states.length);
for(const b of pw)for(const c of pw)for(const d of pw){p[1]=b;p[2]=c;p[3]=d;for(let i=1;i<4;i++)U[i+1]=(U[i]+p[i])%147;for(let i=0;i<states.length;i++){let [k,r,cut]=states[i],x=0;for(let j=0;j<cut.length;j++)x+=p[r+j]*U[cut[j]];co[i]=C(tab[U[r]][(-2*x%147+147)%147],ds[U[k]]);}for(const [den,cell]of geom){let sum=0;for(let [key,l]of cell)sum+=co[key]*l;if(840%den)throw Error('vertex');mem[U[4]]=Math.min(mem[U[4]],sum*(840/den)*65536);}}
if(mem.includes(inf))throw Error('unseen');let vals={};for(let m=4;m<=11;m++){if(m>4){let nx=Array(147).fill(inf);for(let u=0;u<147;u++)for(let b of pw){let v=(u+b)%147,g=D/168*C(tab[v][0],ds[v]),l=D/168*C(14,ds[v]);if((l+mem[u])%2)throw Error('rounding');nx[v]=Math.min(nx[v],mem[u],g,(mem[u]+l)/2);}mem=nx;}vals[m]=Q(BigInt(Math.min(...mem)),BigInt(D)).join('/');}
if(vals[11]!=='23/448'||(23/448-1/24)*20000000<89*1100+336+25)throw Error('cutoff');return {planes,vertices:geom.length,cellTypes:states.length,residueTuples:pw.length**3,geometryResidueEvaluations:geom.length*pw.length**3,cumulativeLowerBounds:vals};}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
