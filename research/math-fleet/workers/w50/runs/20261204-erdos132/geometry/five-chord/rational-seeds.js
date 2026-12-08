'use strict';
const P=require('./projection.js'),Seven=require('./seven-known.js'),A=require('./one-old-axial.js'),E=require('./one-old-special.js'),Two=require('./two-old-axial.js');
const {data,C,scale,add,sub,mul,gcd,quo,without,key,prim}=P;
function classify(f,conditions,consume){
  function visit(F,i,labels){
    while(i<conditions.length){
      const g=gcd(F,conditions[i]);
      if(g.length>1&&g.length!==F.length){
        visit(g,i+1,[...labels,true]);visit(quo(F,g),i+1,[...labels,false]);return;
      }
      labels.push(g.length===F.length);i++;
    }
    consume(F,labels);
  }
  visit(f,0,[]);
}
function charts(chart){
  const D=data(chart),out=[],low=E.lowOrder(chart);
  const banned=[...low];for(let i=0;i<5;i++){banned.push(D.old[i]);for(let j=0;j<i;j++)banned.push(sub(D.old[i],D.old[j]))}
  function emit(seed,radial,kind,indices){
    const c=seed,v=Seven.predicted(D.p,c),old=D.old.map(g=>mul(g,c.M));
    let f=A.drop(radial,[...banned,c.M,sub(c.B,scale(c.M,2)),...v]);
    if(f.length<=1)return;
    const all=[...old,...v],cond=[],pairs=[];
    for(let i=5;i<all.length;i++)for(let j=0;j<i;j++){cond.push(sub(all[i],all[j]));pairs.push([i,j])}
    classify(A.squarefree(f),cond,(F,eq)=>{
      const lab=all.map((_,i)=>i);
      for(let n=0;n<eq.length;n++)if(eq[n]){const [i,j]=pairs[n];lab[i]=lab[j]}
      const labels=[...new Set(lab)];
      if(labels.length<7||labels.length>8)return;
      if(kind==='off'&&new Set(lab.slice(5)).size!==6)return;
      out.push({p:key(F),c:[c.M,c.B,c.X,c.Y].map(key),v:labels.map(i=>key(all[i])),kind,indices});
    });
  }
  for(let i=0;i<6;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
    for(let a=0;a<5;a++)for(let b=0;b<5;b++)if(a!==b)for(let h=0;h<5;h++)if(h!==a&&h!==b){
      const c=Seven.cramer(D.p,i,j,k,[a,b,h].map(z=>D.old[z]),C(1));
      const r=Seven.radial(c);if(r.length)emit(c,r,'off',[i,j,k,a,b,h]);
    }
  }
  for(const r of Two.enumerate(chart).records){
    const axis=D.axes[r.axis],n=r.n.split(',').map(BigInt),d=r.d.split(',').map(BigInt);
    const c={M:d,B:add(mul(D.old[r.j],d),mul(axis.h[r.h],n)),X:mul(axis.v[0],n),Y:mul(axis.v[1],n)};
    emit(c,r.p.split(',').map(BigInt),'axis',[r.axis,r.h,r.l,r.j,r.k]);
  }
  return {chart,out};
}
module.exports={classify,charts};
