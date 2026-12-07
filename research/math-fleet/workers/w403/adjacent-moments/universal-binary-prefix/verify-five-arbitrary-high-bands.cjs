'use strict';
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;function Q(n,d=1n){if(d<0n){n=-n;d=-d;}const t=gcd(n,d);return[n/t,d/t]}const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);function cycle(v){let [n,d]=v,seen=new Map(),seq=[];while(!seen.has(n)){seen.set(n,seq.length);const b=Number(n&1n);seq.push(b);n=(n-BigInt(b)*d)/2n;}const k=seen.get(n),body=seq.slice(k);return{pre:seq.slice(0,k),body,ones:body.reduce((a,b)=>a+b,0),len:body.length,dens:body.reduce((a,b)=>a+b,0)/body.length};}function spr(v){const {pre,body}=cycle(v);const sum=s=>s.reduceRight((a,b)=>4n*a+BigInt(b),0n);return add(Q(sum(pre)),Q((4n**BigInt(pre.length))*sum(body),1n-4n**BigInt(body.length)));}function F(v){return add(add(mul(Q(-3n),mul(v,v)),mul(Q(-6n),spr(v))),spr(mul(Q(3n),v)));}function row(w){let x=Q(BigInt(-w),21n),x3=mul(Q(3n),x),fx=F(x),a=cycle(x),b=cycle(x3),c=cycle(fx);return{w,fx:fx.join('/'),a:[a.ones,a.len],b:[b.ones,b.len],c:[c.ones,c.len],delta:b.dens-a.dens,gain:(b.dens-a.dens)*2+c.dens*3};}

function ck(x,s){if(!x)throw Error(s);}
function residue(v,M){let [n,d]=v,x=1n;for(let w=1n;w<M;w*=w===1n?2n:w)x=x*(2n-d*x)&(M-1n);return n*x&(M-1n);}
function area(x,n,b){let a=0;for(let i=0;i<n;i++,x>>=1n)a+=Number(x&1n)*(b+i);return a;}
function phases(){let I=[],non=0,max=0,min=1,tab={};
for(let w=1;w<=147;w++){const p=F(Q(-BigInt(w),21n));for(let k=0;k<147;k++){
const f=add(p,Q(BigInt(k),147n)),z=cycle(f);ck(28665n%f[1]===0n&&z.len<=84,"den/period");max=Math.max(max,z.len);
if(f[1]===1n){ck(w%21===0&&k===49,"unexpected integer");I.push([w,k]);continue;}
min=Math.min(min,z.dens);ck(6*z.ones>=z.len,"density");non++;const id=z.ones+"/"+z.len;tab[id]=(tab[id]||0)+1;
}}return {phases:147*147,nonintegral:non,integerResidues:I,minimumNonintegralDensity:min===1/6?"1/6":min,maximumPeriod:max,nonintegralHistogram:tab};}
function fixture(anchors,blocks,d,c){
const m=anchors.length,ev=new Set([0,d]),maxB=Math.max(...blocks.map(x=>x.toString(2).length));
let w=0n;for(let i=0;i<m;i++){const b=blocks[i].toString(2).length,a=anchors[i];ck(a+b<=(anchors[i+1]??d),"overlap");w+=blocks[i]<<BigInt(a);for(const u of[a,2*a,...anchors.slice(0,i+1).map(j=>j+a)])if(u<d)ev.add(u);}
const es=[...ev].sort((a,b)=>a-b),R=2*d+17,s=R-d-1,t=2*s-R,M=1n<<BigInt(d),x=Q(-w,21n);
const actual=[x,mul(Q(3n),x),add(F(x),Q(BigInt(c)))].map(v=>residue(v,M));
let ng=0,congs=0,neg=0,early=0;
for(let k=1;k<es.length;k++){
 const l=es[k-1],u=es[k],N=1n<<BigInt(u);let V=0n,P=0n,A=0n;
 for(let i=0;i<m;i++){let j=anchors[i],z=blocks[i]<<BigInt(j);if(j<=l)V+=z;if(2*j<=l)P+=z;for(let v=0;v<m;v++)if(anchors[v]+j<=l)A+=z*(blocks[v]<<BigInt(anchors[v]));}
 const good=V===P,p=Q(-P,21n),v=Q(-V,21n),h=add(add(F(p),Q(P*P-A,147n)),Q(BigInt(c))),parts=[v,mul(Q(3n),v),h];
 let raw=0;
 parts.forEach((q,i)=>{const b=residue(q,N);ck(b===(actual[i]&(N-1n)),"congruence");congs++;raw+=(i===0?-1:1)*area(b>>BigInt(l),u-l,i===2?3*R+t+l:R+s+l);});
 if(h[1]===1n){ck(!good&&P%21n===0n,"integer origin");if(h[0]>=0n){ck(l<28&&u<=54,"integer sign counterexample");early++;}else neg++;}
 const floor=good?3*R*(u-l)/4:-(u*(u-1)-l*(l-1))/12;
 const err=R*(20*maxB+20*Math.ceil(Math.log2(m+1))+1000)+((h[1]===1n&&h[0]>=0n)?112*R:0);
 ck(raw+err>=floor,"weighted bound");if(good)ng+=u-l;
}ck(ng*2**(m-1)>=d,"uncovered");return[congs,neg,early];}
function run(){const table=phases();let ns=0,sum=[0,0,0];
for(const d of [24,49,80,179,405,779,1391])for(let seed=1;seed<=42;seed++){const aa=[...new Set([0,(seed*7)%d,(seed*13)%d,(seed*23)%d,(seed*39)%d])].sort((a,b)=>a-b);const bs=aa.map((u,i)=>{const b=Math.min((aa[i+1]??d)-u,1+(seed+i)%4);return BigInt(1|(((1<<b)-1)&(0x596e>>(i%8))));});
const r=fixture(aa,bs,d,seed%97);r.forEach((a,i)=>sum[i]+=a);ns++;}
for(const j of [6,30]){const w=21n+(49n<<BigInt(j)),d=120,n=1n<<BigInt(d),a=residue(Q(-w,21n),n),C=(21n*a+w)/n; const c=Number(96n-C);ck(c>=0&&c<=96,"fixture carry");const r=fixture([0,2,j],[1n,5n,49n],d,c);r.forEach((a,i)=>sum[i]+=a);ns++;}ck(sum[1]>0&&sum[2]>0,"both integer signs");const d0=2**24;ck(1/192-26*(20/200000+(20*3+1000)/d0)-112/d0>1/2048,"endpoint");
return{...table,segmentFixtures:ns,exactCongruences:sum[0],negativeIntegerCells:sum[1],earlyNonnegativeIntegerCells:sum[2],largestWord:1391,cutoff:d0};}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
