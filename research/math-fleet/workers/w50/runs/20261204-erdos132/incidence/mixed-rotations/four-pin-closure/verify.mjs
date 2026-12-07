import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

export function modularCertificate(sites,p){
 const red=x=>((x%p)+p)%p;const pow=(x,n)=>{let y=1;x=red(x);while(n>0){if(n%2)y=red(x*y);x=red(x*x);n=Math.floor(n/2);}return y;};const inv=x=>{if(red(x)===0)throw Error('singular denominator');return pow(x,p-2);};
 if(!Number.isSafeInteger(p)||p>1000000||p%120!==1)throw Error('incompatible prime');for(let i=2;i*i<=p;i++)if(p%i===0)throw Error('composite modulus');
 let w=1;while(w<p&&!(pow(w,120)===1&&[2,3,5].every(l=>pow(w,120/l)!==1)))w++;if(w===p)throw Error('no primitive root');
 const xval=r=>{const [num,den]=r.point.split('/');const coeff=num.split('_').map(Number);if(!coeff.every(v=>Number.isSafeInteger(v)&&Math.abs(v)<=1000)||!Number.isSafeInteger(Number(den))||Number(den)>1000)throw Error('unexpected input height');
 return red(coeff.reduceRight((a,b)=>red(a*w+b),0)*inv(Number(den)));};
 const out=[];for(const row of sites){const x=xval(row),checks=[];for(const H of [1,2])for(const I of [1,2]){const p0=red(x-red(H*inv(3))),q=red(x-red(I*inv(3))),P=red(p0*p0+2*inv(9)),Q=red(q*q+2*inv(9)),l=red(q*P),m=red(2*p0*Q-l),k=red(p0*q);checks.push(red(3*l*l+m*m-4*k*k));}out.push({x,checks});}
 return {p,primitive120:w,siteResults:out,tests:out.length*4,zeroes:out.flatMap(q=>q.checks).filter(z=>z===0).length};
}

const expected=JSON.parse(readFileSync(new URL('./mod241.json',import.meta.url),'utf8'));
const sites=JSON.parse(readFileSync(new URL('./seven-observers.json',import.meta.url),'utf8'));
if(process.argv[2]){const parent=JSON.parse(readFileSync(process.argv[2],'utf8'));assert.deepEqual(sites,parent.axial.sites);}
const result=modularCertificate(sites,241);
assert.deepEqual(result,expected);
assert.equal(result.zeroes,0);
console.log(JSON.stringify(result,null,2));
