'use strict';
const {modelNineCurves,sumCurves,nztrim,primitiveZ,gcdZ,gbig,divZ,biabs,diffZ}=require('./six-higher-model-nine-projection.js');
function components(inputs){const list=[];for(let p of inputs){p=primitiveZ(p);for(let j=0,N=list.length;j<N&&p.length>1;j++){const g=gcdZ(list[j],p);if(g.length<2)continue;const a=divZ(list[j],g);if(a.length>1){list[j]=a;list.push(g);}p=divZ(p,g);}if(p.length>1)list.push(p);}return list;}
function addZ(p,q){return nztrim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]??0n)+(q[i]??0n)));}
function cosineBasis(rows,vertical){const all=[...vertical,...rows.flatMap(q=>q.projectedFactors||[]).map(p=>p.map(BigInt))],out=[];for(let p of all){
 const dp=p.slice(1).map((a,i)=>a*BigInt(i+1));p=divZ(p,gcdZ(p,dp));p=gcdZ(p,p.slice().reverse());for(const q of [[1n,-1n],[1n,1n],[1n,0n,1n]]){const t=divZ(p,q);if(t!==null)p=t;}
 if(p.length<=1)continue;if(p.length%2!==1||p.some((a,i)=>a!==p.at(-1-i)))throw Error('nonreciprocal remainder');const m=(p.length-1)/2;let a=[2n],b=[0n,1n],v=[p[m]];for(let i=1;i<=m;i++){v=addZ(v,b.map(q=>q*p[m+i]));[a,b]=[b,diffZ([0n,...b],a)];}out.push(v);}
 return components(out);}
function srem(p,q){p=p.slice();while(p.length>=q.length){const m=p.length-q.length,a=p.at(-1),b=q.at(-1),s=b>0n?1n:-1n,g=gbig(a,b);p=p.map(x=>x*biabs(b/g));for(let j=0;j<q.length;j++)p[m+j]-=q[j]*(a/g)*s;nztrim(p);const c=p.reduce(gbig,0n);if(c>1n)p=p.map(t=>t/c);}return p;}
const dZ=p=>p.slice(1).map((v,i)=>v*BigInt(i+1));
function sturm(p){const a=[p,dZ(p)];while(a.at(-1).length){const q=srem(a.at(-2),a.at(-1)).map(x=>-x);if(!q.length)break;a.push(q);}return a;}
const S=1n<<100n;
function scaledSign(p,x){let v=0n,z=1n;for(let i=p.length-1;i>=0;i--){v=v*x+p[i]*z;z*=S;}return v===0n?0:v>0n?1:-1;}
function variations(s,x,right){let v=0,last=0;for(let p of s){let a=scaledSign(p,x),sign=1;while(!a){p=dZ(p);if(!right)sign=-sign;a=scaledSign(p,x);}a*=sign;if(a===-last)v++;last=a;}return v;}
function isolates(p){const seq=sturm(p),roots=[];function visit(a,b,n){if(!n)return;if(b-a<=1n){if(n!==1)throw Error('isolation precision');roots.push([a,b]);return;}
 const m=(a+b)>>1n,t=scaledSign(p,m);if(!t)roots.push([m,m]);const left=variations(seq,a,true)-variations(seq,m,false),right=variations(seq,m,true)-variations(seq,b,false);if(left+right+(t?0:1)!==n)throw Error('count mismatch');visit(a,m,left);visit(m,b,right);}
 const a=-2n*S,b=2n*S;if(!scaledSign(p,a)||!scaledSign(p,b))throw Error('endpoint');visit(a,b,variations(seq,a,true)-variations(seq,b,false));return roots;}
const int=(v)=>[BigInt(v)*S,BigInt(v)*S],loDiv=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b),hiDiv=(a,b)=>-loDiv(-a,b);
const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[1],-a[0]],minus=(a,b)=>plus(a,neg(b));
function times(a,b){const p=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]],m=p.reduce((x,y)=>x<y?x:y),M=p.reduce((x,y)=>x>y?x:y);return [loDiv(m,S),hiDiv(M,S)];}
const frac=(v,n)=>[loDiv(v[0],n),hiDiv(v[1],n)],twice=v=>plus(v,v),over=(a,b)=>a[0]<=b[1]&&b[0]<=a[1];
function floorRoot(n){if(n<0n)throw Error('negative root');if(n<2n)return n;let s=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const q=(s+n/s)/2n;if(q>=s)return s;s=q;}}
function radical(v){if(v[1]<0n)return null;const a=floorRoot((v[0]>0n?v[0]:0n)*S),b=floorRoot(v[1]*S);return [a,b*b===v[1]*S?b:b+1n];}
function gridCase(A,B,sign){
 const a=frac(A,2n),b=frac(B,2n),s=radical(minus(int(1),times(a,a))),w=radical(minus(int(1),times(b,b))),t=sign<0?neg(w):w;
 const c=plus(times(a,b),times(s,t)),d=minus(times(a,b),times(s,t)),y=minus(times(a,t),times(b,s));
 const H=[a,neg(a),b,neg(b),c,neg(c),d,int(-1)].map(v=>minus(int(2),twice(v)));
 const pins=[[a,neg(s)],[c,y],[neg(c),neg(y)],[b,t]];
 const sq=u=>times(u,u);let records=0;const C=[];for(let i=0;i<8;i++)for(let j=0;j<8;j++){
 const x=frac(minus(H[j],H[i]),4n),r=radical(minus(H[i],sq(minus(x,int(1)))));if(r===null)continue;
 for(const z of r[1]===0n?[r]:[r,neg(r)]){if(pins.every(([p,q])=>{const v=plus(sq(minus(x,p)),sq(minus(z,q)));return over(v,int(0))||H.some(h=>over(h,v));})){records++;C.push([i,j,z===r?1:-1]);}}}
 // The two anchor points themselves have zero distances at one anchor and are excluded from the positive old-pair loop.
 return {upper:records+2,nearCollisions:H.flatMap((t,i)=>H.flatMap((v,j)=>j<i&&over(t,v)?[[i,j]]:[])),records:C};}
function completeModelNine(rows,chart){if(rows.length!==175||rows.some((v,i)=>v.idx!==i))throw Error('missing projection receipt');const reduced=modelNineCurves(chart),basis=cosineBasis(rows,reduced.vertical),roots=basis.flatMap((p,id)=>isolates(p).map(bounds=>({id,bounds})));
 for(let i=0;i<roots.length;i++)for(let j=0;j<i;j++)if(over(roots[i].bounds,roots[j].bounds))throw Error('isolated cosine intervals overlap');
 const exactCollision=(i,j)=>{if(i===j)return true;const I=roots[i].bounds,K=neg(roots[j].bounds);if(I[0]!==K[0]||I[1]!==K[1])return false;const q=primitiveZ(basis[roots[j].id].map((v,k)=>k%2?-v:v));return q.join()===primitiveZ(basis[roots[i].id]).join();};
 let collisions=0,max=0;const histogram={},cases=[];for(let i=0;i<roots.length;i++)for(let j=i;j<roots.length;j++)for(const sign of [1,-1]){
 if(exactCollision(i,j)){collisions++;continue;}const v=gridCase(roots[i].bounds,roots[j].bounds,sign);histogram[v.upper]=(histogram[v.upper]||0)+1;max=Math.max(max,v.upper);cases.push([i,j,sign,v.upper]);}
 return {sectionModel:9,rawSumDifferenceEquations:sumCurves(chart).length,nonverticalCurves:rows.length,containedInDiscriminant:rows.filter(q=>q.forbidden).length,exactProjectedRootUnions:rows.reduce((n,q)=>n+(q.exactRootUnions||0),0),cosineBasis:basis.map(p=>p.map(String)),cosineRoots:roots.map(q=>({polynomial:q.id,lower:q.bounds[0].toString(),upper:q.bounds[1].toString()})),intervalDenominator:S.toString(),sameOrOppositeCosineCases:collisions,distinctCosineCases:cases.length,histogram,largestCertifiedUpperBound:max,cases};}
module.exports={completeModelNine,isolates,S,loDiv,hiDiv,int,plus,neg,minus,times,frac,twice,over,radical};
if(require.main===module){const chart=require('./six-higher-torus-charts.js').torus(require('./six-circular-angular-sections.json').higherSections[9]);const rows=Array.from({length:18},(_,i)=>require('./six-higher-model-nine-projection/chart-'+String(i*10).padStart(3,'0')+'.json')).flat();console.log(JSON.stringify(completeModelNine(rows,chart)));}
