import {readFileSync} from 'node:fs';
import {R,add,sub,mul,div,sq,cmp,root,lcm} from '../../projective-grids/two-marked-family.mjs';
import {buildRationalPointPool} from '../../projective-grids/rational-origin-search.mjs';
import sieve from '../../cremona-origins/common-origin-gcd.cjs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
import source from './arbitrary.cjs';
const {gcd,compatibleSubsets}=sieve;
function actualCharts(pool){
 const roots=pool.roots.slice().sort((a,b)=>a<b?-1:1);const e=roots[0],unit=gcd(roots[1]-e,roots[2]-e),p=(roots[1]-e)/unit,q=(roots[2]-e)/unit;
 const all=pool.values.map(([n,d])=>R(n-e*d,d*unit));const v=all.filter(([n,d])=>n>2n*q*d&&q*(q-p)*d*d<p*n);
 const rg=(a,b)=>R(gcd(a[0],b[0]),lcm(a[1],b[1]));const origins=new Map,hits=[],seen=new Set;let tests=0,candidates=0,max=0;
 for(let i=0;i<v.length;i++)for(let j=i+1;j<v.length;j++){
  const g=rg(v[i],v[j]),h=rg(sub(v[i],R(p)),sub(v[j],R(p))),ng=(g[0]-1n)/(q*g[1]),nh=(h[0]-1n)/((q-p)*h[1]);if(ng<1n||nh<1n)continue;candidates++;
  const use=ng<=nh,kmax=use?ng:nh,base=use?g:h,off=use?0n:p;if(kmax>10000000n)throw Error('pair quotient enumeration exceeds 10 million');for(let k=1n;k<=kmax;k++){tests++;const O=add(R(off),div(base,R(k))),key=O.join('/');if(seen.has(key))continue;seen.add(key);const [a,b]=O,dd=[a,a-p*b,a-q*b];if(dd[2]<=0n)throw Error('origin');const step=dd.reduce(lcm,1n),abc=dd.map(x=>step/x);const marks=[];
  for(const [n,d]of v){const f=n*b-a*d,t=d*step;if(f<=0n||f%t)continue;const x=f/t,y2=abc.reduce((s,c)=>s*(1n+c*x),1n),y=root(y2);if(y*y!==y2)continue;marks.push([String(x),String(y)]);}
  if(marks.length>=2){marks.sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1);hits.push({abc:abc.map(String),origin:key,marks});max=Math.max(max,marks.length);}
 }}
 return{candidates,tests,origins:seen.size,atLeastTwo:hits,max};
}
function projectArbitrary(row,rad,build,cliques){
 const model=row.marks, sum=BigInt(row.center),[w4,w3,aa,bb,cc]=row.coeff.map(BigInt),[num,den]=row.tau.map(BigInt),[n,d]=row.witness.map(BigInt),t=R(num,den),r=R(6n*n-sum*d,d);
 const L=16n*(aa*num-bb*den)*den,M=-16n*aa*num*num+32n*bb*num*den+(-16n*cc+8n*aa*w4)*den*den,C=-16n*bb*num*num+(32n*cc-8n*aa*w4)*num*den+8n*aa*w3*den*den;
 const A=add(R(M),mul(R(3n*L),r)),B=mul(R(L),add(add(mul(R(3n*L),sq(r)),mul(R(2n*M),r)),R(C)));
 const signed=[...model.map(v=>R(6n*BigInt(v)-sum)),t],rootsDirect=row.roots;
 const coords=signed.map(z=>{const pp=add(add(mul(R(2n),mul(sq(z),z)),mul(R(w4),z)),R(w3));const y=add(mul(R(4n*den),mul(sub(z,t),pp)),R(aa*den));return [mul(R(L),sub(z,r)),mul(R(L),y)];});
 let roots,points;
 if(rootsDirect){roots=rootsDirect.map(([p,q])=>mul(R(L),sub(R(BigInt(p),BigInt(q)),r)));points=coords;}
 else{const br=R(root(B[0]),root(B[1]));if(cmp(sq(br),B))throw Error('isogeny square');roots=[R(0n),add(A,mul(R(2n),br)),sub(A,mul(R(2n),br))];points=coords.filter(p=>p[0][0]).map(([X,Y])=>[add(add(X,A),div(B,X)),mul(Y,sub(R(1n),div(B,sq(X))))]);}
 roots.sort(cmp);const offset=roots[0],scale=roots.reduce((d,e)=>lcm(d,e[1]),1n);
 const es=roots.map(e=>mul(sub(e,offset),R(scale*scale))[0]);let common=gcd(es[1],es[2]),fac=1n;
 for(let j=2n;j<=10000n&&j*j<=common;j++)while(common%(j*j)===0n){common/=j*j;fac*=j;}
 const scale2=R(scale*scale,fac*fac),scale3=R(scale**3n,fac**3n);const rootOut=roots.map(e=>{const [x,y]=mul(sub(e,offset),scale2);if(y!==1n)throw Error('model scaling');return x;});
 const fmt=q=>q[1]===1n?String(q[0]):q.join('/');const start=points.map(([X,Y])=>[fmt(mul(sub(X,offset),scale2)),fmt(mul(Y,scale3))]);const pool=build(rootOut,start,rad);const cset=cliques(pool,6);
 return {input:model,neighbor:!rootsDirect,roots:rootOut.map(String),generators:start,radius:rad,words:pool.words,abscissas:pool.values.length,compatible:cset.counts,actual:actualCharts(pool)};
}
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const range=source.arbitrarySextics(45,0,0);
if(JSON.stringify(range)!==JSON.stringify(read('range45.json')))throw Error('Sextic census mismatch');
const out=range.patterns.map(r=>{const z=projectArbitrary(r,4,buildRationalPointPool,compatibleSubsets);return {marks:r.marks,tau:r.tau,roots:z.roots,counts:z.compatible,words:z.words,abscissas:z.abscissas,actual:z.actual};});
if(JSON.stringify(out)!==JSON.stringify(read('range45-pools.json')))throw Error('Projection mismatch');
const unique=new Map;for(const r of out)for(const h of r.actual.atLeastTwo){const key=h.abc.join(',');if(!unique.has(key))unique.set(key,h.abc);}
const complete=[...unique.values()].map(abc=>genericCover(abc.map(Number)));
if(JSON.stringify(complete)!==JSON.stringify(read('range45-complete.json')))throw Error('Positive fibers mismatch');
console.log(JSON.stringify({shapes:range.shapes,curves:out.length,complete:complete.length}));
