import {readFileSync} from 'node:fs';
import {R,add,sub,mul,div,sq,cmp,root,lcm} from '../../projective-grids/two-marked-family.mjs';
import {buildRationalPointPool} from '../../projective-grids/rational-origin-search.mjs';
import sieve from '../../cremona-origins/common-origin-gcd.cjs';
const {gcd,compatibleSubsets}=sieve;
function project(model,rootsDirect,rad,build,cliques) {
 const [a,b,c,num,den,n,d]=model.map(BigInt), t=R(num,den), r=R(n,d),I=[a*a,b*b,c*c],s=I[0]+I[1]+I[2],g=I[0]*I[1]*I[2],l=4n*(I[0]*I[1]+I[0]*I[2]+I[1]*I[2])-s*s;
 const L=16n*l*num*den,M=-16n*l*num*num+(-8n*l*s+64n*g)*den*den,C=(8n*l*s-128n*g)*num*den;
 const A=add(R(M),mul(R(3n*L),r)),B=mul(R(L),add(add(mul(R(3n*L),sq(r)),mul(R(2n*M),r)),R(C)));
 const signed=[...I.flatMap((i,j)=>[R([a,b,c][j]),R(-[a,b,c][j])]),t];
 const coords=signed.map(z=>{const h=add(mul(R(8n*den),mul(sub(z,t),sub(mul(sq(z),z),mul(R(s,2n),z)))),R(l*den));return [mul(R(L),sub(z,r)),mul(R(L),h)];});
 let roots,points;
 if(rootsDirect){roots=rootsDirect.map(([p,q])=>mul(R(L),sub(R(BigInt(p),BigInt(q)),r)));points=coords;}
 else{const br=R(root(B[0]),root(B[1]));if(cmp(sq(br),B))throw Error('isogeny square');roots=[R(0n),add(A,mul(R(2n),br)),sub(A,mul(R(2n),br))];points=coords.filter(p=>p[0][0]).map(([X,Y])=>[add(add(X,A),div(B,X)),mul(Y,sub(R(1n),div(B,sq(X))))]);}
 roots.sort(cmp);const offset=roots[0],scale=roots.reduce((d,e)=>lcm(d,e[1]),1n);
 const es=roots.map(e=>mul(sub(e,offset),R(scale*scale))[0]);let common=gcd(es[1],es[2]),fac=1n;
 for(let j=2n;j<=10000n&&j*j<=common;j++)while(common%(j*j)===0n){common/=j*j;fac*=j;}
 const scale2=R(scale*scale,fac*fac),scale3=R(scale**3n,fac**3n);const rootOut=roots.map(e=>{const [x,y]=mul(sub(e,offset),scale2);if(y!==1n)throw Error('model scaling');return x;});
 const fmt=q=>q[1]===1n?String(q[0]):q.join('/');const start=points.map(([X,Y])=>[fmt(mul(sub(X,offset),scale2)),fmt(mul(Y,scale3))]);const pool=build(rootOut,start,rad);const cset=cliques(pool,6);
 return {input:model,neighbor:!rootsDirect,roots:rootOut.map(String),generators:start,radius:rad,words:pool.words,abscissas:pool.values.length,compatible:cset.counts};
}
function progressionPairs(limit){const byModel=new Map;for(let u=2;u<=limit;u++)for(let v=1;v<u;v++){if((u-v)%2===0||gcd(BigInt(u),BigInt(v))!==1n)continue;const i=BigInt(u),j=BigInt(v),m=i*i-j*j,n=2n*i*j,b=i*i+j*j,a=m>n?m-n:n-m,c=m+n;
 const q=R(b**3n,4n*a*c),z=R(a*c,b),model=[Number(a),Number(b),Number(c),String(q[0]),String(q[1]),Number(z[0]),Number(z[1])];if(!Number.isSafeInteger(model[5]))throw Error('input bound');byModel.set([a,b,c].join(','),model);}return [...byModel.values()];}
function residueRank(row){const e=row.roots.map(BigInt),points=[...row.generators,[String(e[0]),'0'],[String(e[1]),'0']],factors=points.map(([text,y])=>{const[n,d=1n]=text.split('/').map(BigInt);return e.slice(0,2).map((v,i)=>{let u=(n-v*d)*d;if(!u)u=(v-e[(i+1)%3])*(v-e[(i+2)%3]);return u;});});
 function leg(n,p){const P=BigInt(p);let a=Number((n%P+P)%P);if(!a)return 0;let b=(p-1)/2,x=1;while(b){if(b%2)x=x*a%p;a=a*a%p;b=Math.floor(b/2);}return x===p-1?-1:1;}
 const basis=new Map,witness=[];for(let p=3;p<2000;p+=2){let ok=true;for(let q=3;q*q<=p;q+=2)if(p%q===0){ok=false;break;}if(!ok)continue;
 for(let j=0;j<2;j++){const signs=factors.map(f=>leg(f[j],p));if(signs.includes(0))continue;const mask=signs.reduce((v,t,i)=>v|(t===-1?1<<i:0),0);let w=mask;for(let i=0;i<points.length;i++)if(w&(1<<i)){if(basis.has(i))w^=basis.get(i);else{basis.set(i,w);witness.push([p,j,mask]);break;}}}}
 return {rankAtLeast:Math.max(0,basis.size-2),witness};}
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const range=read('range80.json'), expected=read('projected.json'),all=[...range.split,...range.neigh.map(model=>({model}))];
const projectRow=(m,r,rad)=>project(m,r,rad,buildRationalPointPool,compatibleSubsets);
const seventeen=all.map(r=>{const o=projectRow(r.model,r.roots,5);return {...o,descent:residueRank(o)};});
const models=progressionPairs(60);
function batch(rows,rad){return rows.map(m=>{const r=projectRow(m,null,rad);return {abc:m.slice(0,3),words:r.words,abscissas:r.abscissas,compatible:r.compatible};});}
const short=batch(models,2),deep=batch(models.slice(0,120),4);
if(JSON.stringify({seventeen,short,deep})!==JSON.stringify(expected))throw Error('Exact replay mismatch');
console.log(JSON.stringify({curves:seventeen.length,short:short.length,deep:deep.length}));
