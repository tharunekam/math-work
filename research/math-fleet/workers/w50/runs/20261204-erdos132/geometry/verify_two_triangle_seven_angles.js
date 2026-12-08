'use strict';
const {integerPolynomials}=require('./verify_eight_seven_chords.js');
const {fullTriangleSeedKernel}=require('./verify_two_triangle_full_seed.js');
const {triangleSeedOrbits}=require('./two_triangle_seed_orbits.js');
function triangleExceptionalRoots(F,f){
 const content=(a,b)=>b?content(b,a%b):a<0n?-a:a;
 function primitive(v){const g=v.reduce(content,0n);return g>1n?v.map(x=>x/g):v;}
 function rem(f,g){let a=f.slice(),y=g.at(-1);while(a.length>=g.length){const n=a.length-g.length,c=a.at(-1),s=y>0n?1n:-1n;a=primitive(F.sub(a.map(z=>z*y*s),Array(n).fill(0n).concat(g.map(z=>z*c*s))));}return a;}
 const handled=[[0,1],[1,1],[-1,1],[1,3],[-1,3],[3,1],[-3,1],[1,2],[-1,2],[1,5],[-1,5]];let g=f;
 for(const [n,d] of handled){const a=[BigInt(-n),BigInt(d)];if(F.gcd(g,a).length===2)g=F.quo(g,a);}
 if(g.length<=1)return {f:g.join(','),real:0};const S=[g,g.slice(1).map((x,i)=>x*BigInt(i+1))];
 while(S.at(-1).length){const t=rem(S.at(-2),S.at(-1));if(!t.length)break;S.push(t.map(x=>-x));}
 function variations(sign){const a=S.map(t=>(t.at(-1)>0n?1:-1)*(sign<0&&t.length%2===0?-1:1));return a.slice(1).filter((x,i)=>x!==a[i]).length;}
 return {f:g.join(','),real:variations(-1)-variations(1)};
}
function sevenSeedAngles(F,orbits,kernel){
 const {gcd,quo,prim,mul,add,sub,shift}=F,sc=(a,k)=>a.map(x=>x*BigInt(k)),key=f=>f.join(',');
 const sf=g=>g.length<=1?prim(g):quo(prim(g),gcd(g,g.slice(1).map((x,i)=>x*BigInt(i+1))));
 const regular=[];let x=[1n],s=[];for(let n=1;n<=15;n++){[x,s]=[sub(x,shift(sc(s,3),1)),add(s,shift(x,1))];if(n%3===0||3*n<=15)regular.push(s);}
 const known=[...regular,[3n,1n],[-3n,1n],[1n,2n],[-1n,2n],[1n,5n],[-1n,5n]];
 const by=[];for(let i=0;i<orbits.length;i++)for(const sign of [1,-1]){const c=kernel(F,orbits[i].tag,sign,true);if(!c)continue;if(c.K.length===7)throw Error('generic seven-label seed');if(c.K.length!==8)continue;
 const fs=[];for(let k=4;k<8;k++)for(let j=0;j<k;j++){let a=sf(c.normE(c.sub(c.K[j],c.K[k])));if(!a.length)throw Error('nonunique generics');for(const z of [c.D,c.v,...known])a=quo(a,gcd(a,z));if(a.length>1)fs.push(a);}
 const pieces=[];for(let f of fs){for(let j=0;j<pieces.length&&f.length>1;j++){const g=pieces[j],d=gcd(f,g);if(d.length<=1)continue;f=quo(f,d);if(key(d)!==key(g)){pieces[j]=d;pieces.push(quo(g,d));}}if(f.length>1)pieces.push(f);}
 const residual=pieces.map(f=>triangleExceptionalRoots(F,f)).filter(x=>x.real>0);by.push({i,tag:orbits[i].tag,sign,remaining:residual});}
 return by;
}

const a=sevenSeedAngles(integerPolynomials(),triangleSeedOrbits(),fullTriangleSeedKernel);require('node:assert/strict').deepEqual(a,require('./two-triangles-seven-angles.json'));console.log(JSON.stringify(a));
