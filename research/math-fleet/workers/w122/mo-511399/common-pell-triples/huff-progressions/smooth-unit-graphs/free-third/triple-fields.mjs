import fs from 'node:fs';
import {firstSieve} from '../../../../projective-grids/single-orbit-exponent-sieve.mjs';
import {balancedOrbits} from '../../../../projective-grids/balanced-pell-orbits.mjs';
const data=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const i=Number(process.argv[3]);const triples=[[i,data[i][0]]];
const curr=triples;const answers=[];
const kernel=n=>{let a=1;for(let j=2;j*j<=n;j++){let v=0;while(n%j===0){n/=j;v++;}if(v%2)a*=j;}return a*n;};
function gcd(a,b){return b?gcd(b,a%b):a}
function field(x,y){let g=gcd(x,y),f=(x/g)*(y/g);if(!Number.isSafeInteger(f))throw Error('inexact field');return f}
function period(d,cap){let w=Math.floor(Math.sqrt(d)),u=0,v=1,z=w,i=0;do{u=v*z-u;v=(d-u*u)/v;z=Math.floor((w+u)/v);if(++i>cap)return 1000000000;}while(z!==2*w);return i}
for(let [i,tt] of curr){
 const fs=tt.map(([h,d])=>kernel(h)*d/gcd(kernel(h),d)**2);
 const options=[];for(let j=0;j<3;j++)for(let k=j+1;k<3;k++){let o=3-j-k,f=field(fs[j],fs[k]);if(f===1)continue;options.push({idx:[j,k,o],D:[f,field(fs[j],fs[o]),field(fs[k],fs[o])],per:period(f,6000)})}
 options.sort((a,b)=>a.per-b.per||a.D[0]-b.D[0]);let out={i,error:'no acceptable field'};
 for(const {idx,D,per} of options){if(per>6000)continue;const row={X:idx.map(j=>tt[j][0]),ds:idx.map(j=>tt[j][1]),D:D.map(String),per:[0,1,1]};
 try{let res=firstSieve(row,65000,850,60000,balancedOrbits);out={i,idx,D,...res};break;}catch(e){out={i,error:String(e)};}}
 answers.push(out);
}
console.log(JSON.stringify(answers));