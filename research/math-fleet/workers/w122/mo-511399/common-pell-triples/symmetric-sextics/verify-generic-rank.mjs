import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {coordinates,localClass,span,parity} from '../five-mark-1-2-53/split-descent.mjs';
function genericFiber(m,n){
 m=BigInt(m);n=BigInt(n);const M=m*m,N=n*n,U=M*M-6n*M*N+N*N,D=(M+N)**2n,A=(4n*U*U+D*D)**2n,S=16n*U*(4n*U*U-D*D)*m*n*(N-M);
 const e=A-2n*S,f=A+2n*S;
 const H=[m*n,(m-n)*n,(m+n)*n,M-3n*N,3n*M-N,M-4n*m*n+N,M-2n*m*n-N,M+2n*m*n-N,M+4n*m*n+N];
 const cols=[[-1n,1n],[1n,-1n],[1n,2n],[e,e],[f,1n],...H.map(x=>[1n,x])];return {roots:[0n,e,f],cols};
}
function genericDescent(parameters,primes){
 const piv=new Map,steps=[];function insert(v){while(v){const i=31-Math.clz32(v);if(!piv.has(i)){piv.set(i,v);return true;}v^=piv.get(i);}return false;}
 insert(1);for(const[m,n]of parameters){const {roots,cols}=genericFiber(m,n);if(roots.some((r,i)=>roots.indexOf(r)!==i))throw Error('singular');
 for(const prime of primes){const l=BigInt(prime),sz=l===2n?8:4,bits=l===2n?3:2;let im=new Set([0]);
 function checkPoint(x,d){const [a,b,c]=coordinates(x,d,roots).map(v=>localClass(v,l));if((a^b^c)!==0)return;const v=a|(b<<bits);if(!im.has(v))im=span([...im,v]);}
 for(const r of roots)checkPoint(r,1n);for(let h=0,pk=1n;h<=30&&im.size<sz;h++,pk*=l)for(let j=1;j<=64&&im.size<sz;j++)for(const r of roots){checkPoint(r+pk*BigInt(j),1n);checkPoint(r-pk*BigInt(j),1n);}
 if(prime===2&&im.size<sz)for(let a=-127;a<=127;a+=2)checkPoint(BigInt(a),2n);if(im.size!==sz)continue;
 const c=cols.map(([x,y])=>localClass(x,l)|(localClass(y,l)<<bits));const added=[];
 for(let h=1;h<1<<(2*bits);h++)if(![...im].some(z=>parity(z&h))){let v=0;for(const[j,x]of c.entries())if(parity(h&x))v|=1<<j;if(insert(v))added.push([h,v]);}
 if(added.length)steps.push({m,n,prime,image:[...im].sort((a,b)=>a-b),added});
 }}
 return {variables:14,kummerUpper:14-piv.size,rankUpper:12-piv.size,steps,pivots:[...piv.entries()]};
}
const result=genericDescent([[2,3],[1,6],[1,2],[1,3],[1,5]],[5,41]);
assert.deepEqual(result,JSON.parse(readFileSync(new URL('generic-rank.json',import.meta.url),'utf8')));
assert.equal(result.kummerUpper,7);assert.equal(result.rankUpper,5);
const [zero,e,f]=genericFiber(2,3).roots;assert.equal(zero,0n);assert.ok(e>0n&&f>0n);
assert.deepEqual([e,f].sort((a,b)=>a<b?-1:1),[4051690105n,10468093945n]);
console.log(JSON.stringify(result));
