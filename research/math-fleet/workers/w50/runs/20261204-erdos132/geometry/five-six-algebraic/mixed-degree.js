'use strict';
const cross=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
function hull(items){const sorted=[...new Map(items.map(p=>[p.toString(),p])).values()].sort((a,b)=>a[0]-b[0]||a[1]-b[1]);if(sorted.length<2)return sorted;const half=a=>{const s=[];for(const p of a){while(s.length>=2&&cross(s.at(-2),s.at(-1),p)<=0)s.pop();s.push(p);}s.pop();return s;};return half(sorted).concat(half(sorted.slice().reverse()));}
const area=P=>Math.abs(P.reduce((s,a,i)=>{const b=P[(i+1)%P.length];return s+a[0]*b[1]-a[1]*b[0];},0));
function bounds(factors){
 const types=new Map();for(let i=0;i<factors.length;i++){const P=hull(factors[i].poly.map(([u,v])=>[u,v])),k=JSON.stringify(P);if(!types.has(k))types.set(k,{P,ids:[]});types.get(k).ids.push(i);}const bank=[...types.values()];
 const dirs=[];for(let a=-3;a<=3;a++)for(let b=0;b<=3;b++)if(b||a>0)dirs.push([a,b]);const determinant=(a,b)=>Math.abs(a[0]*b[1]-a[1]*b[0]);const frames=[];for(let i=0;i<dirs.length;i++)for(let j=0;j<i;j++)if(determinant(dirs[i],dirs[j])===1)frames.push([i,j]);
 const widths=bank.map(({P})=>dirs.map(([a,b])=>{const x=P.map(([u,v])=>a*u+b*v);return Math.max(...x)-Math.min(...x);}));
 let mv=0,box=0;const witnesses={};
 for(let i=0;i<bank.length;i++)for(let j=0;j<=i;j++){if(i===j&&bank[i].ids.length<2)continue;
  const A=bank[i].P,B=bank[j].P,dm=(area(hull(A.flatMap(([a,b])=>B.map(([c,d])=>[a+c,b+d]))))-area(A)-area(B))/2;
  const t=Math.min(...frames.map(([x,y])=>widths[i][x]*widths[j][y]+widths[i][y]*widths[j][x]));if(!Number.isInteger(dm)||dm>t)throw Error('inconsistent convex area');const ids=[bank[i].ids[0],bank[j].ids[i===j?1:0]];
  if(dm>mv){mv=dm;witnesses.mixed=ids;}if(t>box){box=t;witnesses.sylvester=ids;}}
 return {components:factors.length,polygonTypes:bank.length,unimodularFrames:frames.length,sylvesterBound:box,mixedVolumeBound:mv,witnesses};
}
module.exports={bounds};
if(require.main===module){for(const m of [0,1])console.log(m,bounds(require('./factors-'+m+'.json').factors));}
