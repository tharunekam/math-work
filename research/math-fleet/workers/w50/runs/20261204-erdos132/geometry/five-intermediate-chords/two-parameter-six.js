'use strict';
function twoParameterSix(model) {
  if(model.d!==2||model.h!==1||model.H.length!==6)throw Error('expected six chord two-parameter torus');
  // Laurent polynomials in two independent variables over Z.
  const pair=(a,b)=>a+','+b,unpair=s=>s.split(',').map(Number);
  const mono=(a,b,n=1n)=>new Map([[pair(a,b),n]]),one=mono(0,0),zero=new Map();
  function addTo(m,k,n){const v=(m.get(k)||0n)+n;if(v)m.set(k,v);else m.delete(k);}
  function plus(a,b,sign=1n){const r=new Map(a);for(const [k,v] of b)addTo(r,k,sign*v);return r;}
  const minus=(a,b)=>plus(a,b,-1n),equal=(a,b)=>!minus(a,b).size;
  function times(a,b){const r=new Map();for(const [i,x] of a){const [u,v]=unpair(i);for(const [j,y] of b){const [s,t]=unpair(j);addTo(r,pair(u+s,v+t),x*y);}}return r;}
  const key=a=>[...a].sort(([i],[j])=>i.localeCompare(j)).map(([i,v])=>i+':'+v).join(';');
  const P=model.P.map(([a,b,j])=>{if(j)throw Error('nontrivial phase');return [mono(a,b),mono(-a,-b)];});
  const old=[],axes=new Map();
  for(let i=0;i<5;i++)for(let j=0;j<i;j++){
    const h=times(minus(P[i][0],P[j][0]),minus(P[i][1],P[j][1]));
    if(!old.some(H=>equal(H,h)))old.push(h);
    const e=times(P[i][0],P[j][0]);axes.set(key(e),e);
  }
  if(old.length!==6)throw Error('unexpected intrinsic palette');
  const points=[],stats={offWords:0,axisWords:0,unresolvedAxes:0,offSites:0,axisSites:0};
  function insert(X,Y,D,isAxial){
    if(!D.size)throw Error('useless generic basis');
    const DD=times(D,D),U=times(X,Y);
    if(equal(U,DD)||(!X.size&&!Y.size))return;
    if(!isAxial&&[...axes.values()].some(e=>equal(X,times(e,Y))))return;
    const sq=P.map(([a,b])=>times(minus(X,times(D,a)),minus(Y,times(D,b))));
    const labels=old.map(h=>times(h,DD));
    for(const h of sq)if(!labels.some(l=>equal(l,h)))labels.push(h);
    if(labels.length>8)return;
    if(points.some(([x,y,d])=>equal(times(x,D),times(X,d))&&equal(times(y,D),times(Y,d))))return;
    points.push([X,Y,D]);stats[isAxial?'axisSites':'offSites']++;
  }
  for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let k=j+1;k<5;k++){
    const T=minus(P[j][1],P[i][1]),U=minus(P[j][0],P[i][0]),V=minus(P[k][1],P[i][1]),W=minus(P[k][0],P[i][0]);
    const D=minus(times(T,W),times(U,V));
    for(let a=0;a<6;a++)for(let b=0;b<6;b++)for(let c=0;c<6;c++){
      if(a===b||a===c||b===c)continue;stats.offWords++;
      const E=minus(old[a],old[b]),F=minus(old[a],old[c]);
      const X=minus(times(E,W),times(U,F)),Y=minus(times(T,F),times(V,E));
      if(!equal(times(minus(X,times(D,P[i][0])),minus(Y,times(D,P[i][1]))),times(old[a],times(D,D))))continue;
      insert(X,Y,D,false);
    }
  }
  for(const t of axes.values()){
    const proj=[];for(const [a,b] of P){const s=plus(a,times(t,b));if(!proj.some(u=>equal(u,s)))proj.push(s);}
    if(proj.length<4){stats.unresolvedAxes++;continue;}
    for(let i=0;i<proj.length;i++)for(let j=i+1;j<proj.length;j++)for(let a=0;a<6;a++)for(let b=0;b<6;b++){
      if(a===b)continue;stats.axisWords++;
      const D=minus(proj[j],proj[i]),Y=minus(old[a],old[b]);insert(times(t,Y),Y,D,true);
    }
  }
  return {indices:model.P,old:old.length,axes:axes.size,...stats,maximumWithFourCollinear:6+points.length+4*stats.unresolvedAxes,maximumWithThreeCollinear:6+points.length+3*stats.unresolvedAxes};
}
module.exports={twoParameterSix};
