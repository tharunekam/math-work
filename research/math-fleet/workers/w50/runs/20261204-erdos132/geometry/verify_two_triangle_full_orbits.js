'use strict';
const {integerPolynomials}=require('./verify_eight_seven_chords.js');
const {triangleSeedOrbits}=require('./two_triangle_seed_orbits.js');
const {fullTriangleSeedKernel}=require('./verify_two_triangle_full_seed.js');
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
function triangleFullGrade(index,F,orbits,run){
 const orbit=orbits[index],grades=[];for(const sign of [1,-1]){const v=run(F,orbit.tag,sign);if(!v)continue;const unresolved=v.exceptional.map(z=>({...triangleExceptionalRoots(F,z.f.split(',').map(BigInt)),extra:z.extra})).filter(z=>z.real>0);grades.push({...v,unresolved});}
 return {index,...orbit,grades};
}

const ids=process.argv.slice(2).map(Number),orbits=triangleSeedOrbits();for(const i of ids.length?ids:orbits.map((_,i)=>i)){if(!Number.isInteger(i)||!orbits[i])throw Error('unknown seed orbit');console.log(JSON.stringify(triangleFullGrade(i,integerPolynomials(),orbits,fullTriangleSeedKernel)));}
