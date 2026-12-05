function polyMul(a,b,p,q){let z=0;while(b){if(b&1)z^=a;b>>>=1;a*=2;if(a>=q)a^=p}return z}
function check(rows){
 let count=0;
 for(const v of rows){let [m,h,low,eta,y,...rest]=v;const q=2**m,p=q+low,d=q-h,mask=q-1;let xs=rest.slice(0,3);
  function mul(a,b){return polyMul(a,b,p,q)}
  function prod(x,y){let a=x%q,b=Math.floor(x/q),c=y%q,e=Math.floor(y/q),z=mul(b,e);return (mul(a,c)^mul(eta,z))+q*(mul(a,e)^mul(b,c)^z)}
  function power(x){let u=1;for(let n=d;n;n>>>=1){if(n&1)u=prod(u,x);x=prod(x,x)}return u}
  function D(x){let a=power(x),b=power(x+1-2*(x%2));return (a%q^b%q)+q*(Math.floor(a/q)^Math.floor(b/q))}
  if(new Set(xs.flatMap(x=>[x,x+1])).size!==6||xs.some(x=>x%2||x>=q*q||D(x)!==y||D(x+1)!==y))throw Error('different input products');
  count+=6;
 }
 return count;
}
import {readFileSync} from 'node:fs';
const rows=readFileSync(new URL('./raw-witnesses.txt',import.meta.url),'utf8').trim().split('\n').map(l=>l.split(' ').map((v,i)=>i<8?Number(v):v));console.log(JSON.stringify({rows:rows.length,checked_inputs:check(rows)}));
