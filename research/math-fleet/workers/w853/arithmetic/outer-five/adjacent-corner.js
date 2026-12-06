"use strict";
const {permute,setup,residuals,direct}=require('./corner-vertices');
function adjacent(k,part=0,parts=1){
 const ps=permute(k),m=2*k,edges=[];for(const p of ps)for(let j=0;j<k-1;j++)if(p[j]>p[j+1]){const q=p.slice();[q[j],q[j+1]]=[q[j+1],q[j]];edges.push([p,q,j]);}
 const chosen=edges.filter((e,i)=>i%parts===part),needed=new Map();for(const [a,b]of chosen){needed.set(a.join(''),a);needed.set(b.join(''),b);}
 const data=chosen.map(()=>Array.from({length:m+1},(_,p)=>Array.from({length:(p+1)**2},()=>[])));
 for(let T=0;T<=2*m;T++){const X=setup(k,T),values=new Map();for(const [tag,v]of needed)values.set(tag,residuals(X,v));
  chosen.forEach(([a,b],i)=>{const v=values.get(a.join('')),u=values.get(b.join(''));v.forEach((blk,p)=>blk.forEach((z,j)=>data[i][p][j].push(z-u[p][j])));});}
 let polys=0,coeff=0,zero=0,neg=0,p0=null;const first=[],smallNegative=[],smallEqual=[];
 for(const sub of data){const init=sub[0][0][0];if(p0===null||init<p0)p0=init;
  sub.forEach((block,p)=>block.forEach((vals,j)=>{let row=vals.slice(0,m+p+1);polys++;for(let d=0;row.length;d++){const z=row[0];coeff++;if(z<0n){neg++;if(first.length<8)first.push({p,j,d,z:String(z)});}else if(z===0n)zero++;row=row.slice(1).map((v,i)=>v-row[i]);}}));}
 for(let n=k+1;n<=2*k+1;n++){const vals=new Map();for(const [tag,p]of needed)vals.set(tag,direct(n,p));
  for(const [p,q,j]of chosen){const d=vals.get(p.join(''))-vals.get(q.join(''));if(d<=0n)(d===0n?smallEqual:smallNegative).push({n,p:p.join(''),j,d:String(d)});}}
 return {k,part,parts,edges:chosen.length,polys,coeff,zero,neg,first,p0:String(p0),smallNegative,smallEqual};
}
module.exports={adjacent};
if(require.main===module) {const [k,part='0',parts='1']=process.argv.slice(2);const r=adjacent(Number(k),Number(part),Number(parts));console.log(JSON.stringify(r));if(r.neg||r.smallNegative.length||BigInt(r.p0)<0n)process.exitCode=1;}
