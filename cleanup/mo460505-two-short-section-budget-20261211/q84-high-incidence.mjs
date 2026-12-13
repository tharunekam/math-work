// Exact necessary relaxation for q=84,D=45; original model W102.
// No geometric existence conclusion. F_i symmetric, sorted.
const rows=new Map();
const mass9=new Set(["9","3,6","3,3,3","1,1,1,2,2,2","1,1,1,1,1,1,1,1,1"]);
function valid(m,F){
  m=m.filter(x=>x>0).sort((a,b)=>a-b);
  if(F<=6)return m.every(x=>x%3===0);
  if(F===9)return mass9.has(m.join(","));
  if(F===12){
    const r=m.map(x=>x%3).filter(Boolean).sort((a,b)=>a-b);
    const N=r.reduce((s,x)=>s+x,0);
    return N===0||(N===9&&mass9.has(r.join(",")))||(N===12&&r.filter(x=>x===2).length<=4);
  }
  return true;
}
for(const U of [0,1,2,3,4,5,8])for(let Fs=3;Fs<=30-3*U;Fs+=3){
 const Ft=30-3*U-Fs;if(Ft<Fs)continue;
 for(let xs=0;2*xs<=Fs-3;xs++)for(let xt=0;2*xt<=Ft-3;xt++){
 const ys=Fs-3-2*xs,yt=Ft-3-2*xt,c=[];
 for(const [n,g,h,b] of [[xs,2,0,2],[ys,1,0,1],[xt,0,2,2],[yt,0,1,1],[3,0,0,2],[Math.min(U,3),0,0,3],[3,0,0,0]])
   for(let z=0;z<n;z++)c.push([g,h,b]);
 for(let i=0;i<c.length;i++)for(let j=i;j<c.length;j++)for(let k=j;k<c.length;k++){
  const e=c.map((_,z)=>+(z===i)+ +(z===j)+ +(z===k));
  if(!valid(c.map((v,k)=>v[0]+e[k]),Fs)||!valid(c.map((v,k)=>v[1]+e[k]),Ft))continue;
  const M=126+9*U+3*(xs+xt)+c.reduce((s,v,k)=>s+3*(e[k]*e[k]+2*v[2]*e[k]-3*e[k])/2,0);
  if(M<180||(M-180)%9)continue;
  const residual=c.flatMap((v,k)=>e[k]?[ [...v,e[k]] ]:[]).sort((a,b)=>a.join(",").localeCompare(b.join(",")));
  const O=U+ys+yt+c.reduce((s,v,k)=>s+((v[2]+e[k])%2)-(v[2]%2),0);
  const row={U,Fs,Ft,xs,ys,xt,yt,residual,linePairs:(M-180)/9,oddSupport:O};
  rows.set(JSON.stringify(row),row);
 }
 }
}
const result=[...rows.values()];
const remaining=result.filter(r=>r.oddSupport>3 && !(r.linePairs===0 && [5,9].includes(r.oddSupport)));
const hist={};for(const r of result){const k=r.linePairs+","+r.oddSupport;hist[k]=(hist[k]||0)+1;}

// Prior geometry exclusions are pinned in Q84-COLLISION-MOMENTS.md.
const retainedKeys=new Set(["0,13","0,17","1,11","1,15","2,13"]);
const output={baseline:result.length,before:0,after:0,hist:{},surviving:[]};
for(const row of result){
 const k=row.linePairs+","+row.oddSupport;
 if(!retainedKeys.has(k))continue;
 output.before++;
 const c=Array(7).fill(0);
 c[1]=row.ys+row.yt;c[2]=84+row.xs+row.xt;c[3]=row.U;
 c[0]=121-c[1]-c[2]-c[3];
 for(const [s,t,b,e] of row.residual){c[b]--;c[b+e]++;}
 if(c.some(x=>x<0)||c.reduce((s,x)=>s+x,0)!==121||
 c.reduce((s,x,i)=>s+x*i,0)!==195||
 c.reduce((s,x,i)=>s+x*i*(i-1)/2,0)!==105+3*row.linePairs||
 c.reduce((s,x,i)=>s+x*(i%2),0)!==row.oddSupport)throw Error("incidence identity");
 const high=c.slice(3).reduce((s,x,i)=>s+x*(i+3),0);
 output.hist[k]??=[0,0];output.hist[k][0]++;
 if(high>=15){output.after++;output.hist[k][1]++;output.surviving.push({row,c,high});}
}
if(output.baseline!==164||output.before!==21||output.after!==12)throw Error("regression");
console.log(JSON.stringify(output,null,2));
