'use strict';
const {bank,dec,modp,mon,pg}=require('./six-higher-eight-pin-curve-sieve.js');
const prime=65521;
const gg=(a,b)=>b?gg(b,a%b):Math.abs(a);
const trim=p=>{while(p.length&&!p.at(-1))p.pop();return p;};
function sumCurves(chart){
 const {L,merge}=bank(chart),S=[];
 for(let i=0;i<L.length;i++)for(let j=i;j<L.length;j++)S.push({pair:[i,j],value:merge(L[i],L[j])});
 const polys=new Map();for(let i=0;i<S.length;i++)for(let j=0;j<i;j++){
 if(S[i].pair.some(x=>S[j].pair.includes(x)))continue;
 if([S[i],S[j]].some(q=>q.value.size===1&&[...q.value][0][1]===4&&dec([...q.value][0][0]).every(t=>t===0)))continue;
 const P=merge(S[i].value,S[j].value,-1);if(!P.size)continue;
 const F=[...P].sort((a,b)=>a[0]-b[0]),g=F.reduce((m,kv)=>gg(m,kv[1]),0)*Math.sign(F[0][1]);
 const terms=F.map(([k,v])=>[...dec(k),v/g]),s=JSON.stringify(terms);if(!polys.has(s))polys.set(s,{terms,labels:[]});
 polys.get(s).labels.push([S[i].pair,S[j].pair]);}
 return [...polys.values()];
}
const nztrim=p=>{while(p.length&&p.at(-1)===0n)p.pop();return p;};
const biabs=a=>a<0n?-a:a;
function gbig(a,b){while(b){const r=a%b;a=b;b=r;}return biabs(a);}
function primitiveZ(p){p=nztrim(p.slice());if(!p.length)return [];let g=p.reduce(gbig,0n);if(p.at(-1)<0n)g=-g;return p.map(x=>x/g);}
function diffZ(p,q){return nztrim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]??0n)-(q[i]??0n)));}
function prodZ(p,q){if(!p.length||!q.length)return [];const v=Array(p.length+q.length-1).fill(0n);for(const [i,x] of p.entries())for(const [j,y] of q.entries())v[i+j]+=x*y;return nztrim(v);}
function divZ(p,q){p=p.slice();const a=Array(Math.max(0,1+p.length-q.length)).fill(0n);if(!q.length)throw Error('zero denominator');while(p.length>=q.length){const i=p.length-q.length,c=p.at(-1);if(c%q.at(-1))return null;const k=c/q.at(-1);a[i]=k;for(let j=0;j<q.length;j++)p[i+j]-=k*q[j];nztrim(p);}return p.length?null:a;}
function gcdZ(p,q){p=primitiveZ(p);q=primitiveZ(q);while(q.length){while(p.length>=q.length){const m=p.length-q.length,c=p.at(-1),d=q.at(-1),g=gbig(c,d);p=p.map(t=>t*(d/g));for(let j=0;j<q.length;j++)p[j+m]-=q[j]*(c/g);p=primitiveZ(p);} [p,q]=[q,p];}return p;}
const atZ=(p,x)=>p.reduceRight((v,a)=>v*x+a,0n);
function zmat(F,swap=false){if(!F.length)return[];const ix=swap?1:0,iy=1-ix,x0=Math.min(...F.map(q=>q[ix])),y0=Math.min(...F.map(q=>q[iy])),d=Math.max(...F.map(q=>q[iy]))-y0,m=Math.max(...F.map(q=>q[ix]))-x0;
 const c=Array.from({length:d+1},()=>Array(m+1).fill(0n));for(const t of F){if(t[2]!==0)throw Error('rational signs required');c[t[iy]-y0][t[ix]-x0]+=BigInt(t[3]);}return c.map(nztrim);}
function sqrtZ(n){if(n<0n)return null;if(n<2n)return n;let s=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const q=(s+n/s)/2n;if(q>=s)return s*s===n?s:null;s=q;}}
function polynomialSqrt(p){p=nztrim(p.slice());if(!p.length)return [];if(!(p.length%2))return null;const m=(p.length-1)/2,b=sqrtZ(p.at(-1));if(b===null)return null;
 const a=Array(m+1).fill(0n);a[m]=b;for(let j=m-1;j>=0;j--){const d=m+j,s=(p[d]??0n)-Array.from({length:m-j-1},(_,k)=>a[j+1+k]*a[m-1-k]).reduce((v,x)=>v+x,0n);
 if(s%(2n*b))return null;a[j]=s/(2n*b);}return !diffZ(prodZ(a,a),p).length?a:null;}
function primitiveMat(P){let g=[];for(const p of P)g=gcdZ(g,p);if(!g.length)throw Error('zero matrix');
 const A=P.map(p=>divZ(p,g));if(A.some(x=>x===null))throw Error('content division');const s=A.flat().reduce(gbig,0n)*(A.at(-1).at(-1)<0n?-1n:1n);return {content:g,rows:A.map(p=>p.map(t=>t/s))};}
function splitInitial(F,swap){const {content,rows}=primitiveMat(zmat(F,swap));if(rows.length>3)throw Error('quadratic required');if(rows.length<3)return {vertical:content,curves:rows.length===2?[rows]:[]};
 const [c,b,a]=rows,D=diffZ(prodZ(b,b),prodZ(a,c).map(x=>4n*x)),s=polynomialSqrt(D);if(s===null)return {vertical:content,curves:[rows]};
 const fs=[1n,-1n].map(t=>primitiveMat([diffZ(b,s.map(q=>q*t)),a.map(q=>2n*q)]).rows);
 return {vertical:content,curves:fs};}
function evalResultant(L,F){const n=F.length-1;if(n<0)return 0n;if(L.length===1)return L[0]**BigInt(n);if(L.length===2){const [b,a]=L;let z=0n;for(let i=0;i<=n;i++)z+=F[i]*((-b)**BigInt(i))*(a**BigInt(n-i));return z;}
 const [c,b,a]=L;if(!a)throw Error('bad interpolation argument');if(n===0)return F[0]*F[0];const w=F.slice();for(let k=n;k>=2;k--){const z=w[k];for(let j=0;j<k;j++)w[j]*=a;w[k-1]-=z*b;w[k-2]-=z*c;}
 const t=w[1],s=w[0],v=a*s*s-b*s*t+c*t*t,den=a**BigInt(n-1);if(v%den)throw Error('nonintegral resultant');return v/den;}
function interpolate(vals,start){const z=Array(vals.length).fill(0n);let row=vals.slice(),basis=[1n],f=1n;
 for(let i=0;i<vals.length;i++){if(row[0]%f)throw Error('integral interpolation');const t=row[0]/f;for(let j=0;j<basis.length;j++)z[j]+=t*basis[j];row=row.slice(1).map((v,k)=>v-row[k]);basis=prodZ(basis,[-BigInt(start+i),1n]);f*=BigInt(i+1);}
 return primitiveZ(z);}
function resultantZ(L,F){if(!F.length)return [];const xDegree=m=>Math.max(...m.map(v=>v.length-1)),D=(L.length-1)*xDegree(F)+(F.length-1)*xDegree(L);let s=7;while(Array.from({length:D+1},(_,i)=>atZ(L.at(-1),BigInt(s+i))===0n).some(Boolean))s++;
 const vals=Array.from({length:D+1},(_,i)=>{const t=BigInt(s+i);return evalResultant(L.map(p=>atZ(p,t)),F.map(p=>atZ(p,t)));});return interpolate(vals,s);}
function modelNineCurves(chart,swap=false){const curves=new Map(),vertical=new Map();for(const [i,P] of sumCurves(chart).entries()){
 const v=splitInitial(P.terms,swap);if(v.vertical.length>1)vertical.set(v.vertical.join(),v.vertical);
 for(const Q of v.curves){const k=Q.map(p=>p.join()).join(';');if(!curves.has(k))curves.set(k,{rows:Q,parents:[]});curves.get(k).parents.push(i);}}
 return {curves:[...curves.values()],vertical:[...vertical.values()]};}
function countAnchors(chart,swap=false){const {G,L,merge}=bank(chart),g=G.map(q=>q.map(F=>zmat(F,swap)));
 const old=L.map(M=>[...M].map(([k,v])=>[...dec(k),v])),disc=[...old];for(let i=0;i<L.length;i++)for(let j=0;j<i;j++)disc.push([...merge(L[i],L[j],-1)].map(([k,v])=>[...dec(k),v]));
 const curves=modelNineCurves(chart,swap).curves.map(q=>q.rows),D=disc.map(F=>zmat(F,swap));return {g,curves,D};}
function reduceProjection(chart,idx,swap=false){const {curves,g,D}=countAnchors(chart,swap),M=curves[idx],d=chart.H.findIndex(t=>t[0]===0&&t[1]===0);if(d<0)throw Error('diameter missing');
 if(D.some(q=>!resultantZ(M,q).length))return {idx,forbidden:true};
 const H=g.map((fs,r)=>r===d?null:fs.map(F=>resultantZ(M,F))),anchors=H.map((q,r)=>q&&q.every(p=>p.length)?r:null).filter(x=>x!==null);if(!anchors.length)throw Error('irreducible physical curve has all pin colours generic');
 const R=anchors.sort((i,j)=>H[i].reduce((n,p)=>n+p.length,0)-H[j].reduce((n,p)=>n+p.length,0))[0],Hmod=H.map(q=>q?.map(p=>nztrimMod(p))??null);
 function nztrimMod(p){return trim(p.map(v=>modp(Number(v%BigInt(prime)))));}
 const results=new Map();let n=0,cuts=0;for(const p0 of H[R]){
 let p=p0;while(p.length>1&&!p[0])p=p.slice(1);if(p.length<=1)continue;n++;
 for(const r of anchors)if(r!==R&&p.length>1){const A=mon(nztrimMod(p)),ok=A.length===p.length;let L=[1n];for(let j=0;j<H[r].length;j++){const q=H[r][j];if(ok&&pg(A,Hmod[r][j]).length===1)continue;
 const g=gcdZ(p,q);if(g.length>1){const ldiv=divZ(L,gcdZ(L,g));if(!ldiv)throw Error('lcm in integers');L=primitiveZ(prodZ(ldiv,g));}
 if(L.length===p.length)break;}
 p=L;cuts++;}
 if(p.length>1)results.set(p.join(),p.map(v=>v.toString()));
 }
 return {idx,anchors,seedHue:R,nonconstantSeeds:n,exactRootUnions:cuts,projectedFactors:[...results.values()]};}
module.exports={sumCurves,modelNineCurves,reduceProjection,nztrim,primitiveZ,gcdZ,gbig,divZ,biabs,diffZ,prodZ,zmat,primitiveMat,interpolate,atZ};
if(require.main===module){const {torus}=require('./six-higher-torus-charts.js');const chart=torus(require('./six-circular-angular-sections.json').higherSections[9]);console.log(JSON.stringify(reduceProjection(chart,Number(process.argv[2]))));}
