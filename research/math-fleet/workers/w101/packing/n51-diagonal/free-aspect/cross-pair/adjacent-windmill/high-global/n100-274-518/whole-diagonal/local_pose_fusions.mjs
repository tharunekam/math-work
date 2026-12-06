/** Generate simultaneous translations, rotations and slot exchanges.
 * The fleet's exact binary-pose cut chooses a compatible subset. Alternating
 * axis compaction is evaluated on the resulting physical area after each cut. */
function localPoseFusions(side,input,optimizeFusion,solveAxis,overlapProfile,{seed=509,steps=400}={}) {
 const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296;};
 const clamp=(p,lo,hi)=>Math.max(lo,Math.min(hi,p));
 const obj=p=>({k:p[0],x:p[1],y:p[2],width:p[3],height:p[4]});
 const arr=p=>[p.k,p.x,p.y,p.width,p.height];
 let rows=input.map(p=>p.slice()),best=overlapProfile(rows).area,cuts=0,limited=0,history=[];
 const valid=p=>{p[1]=clamp(p[1],0,side-p[3]);p[2]=clamp(p[2],0,side-p[4]);return p;};
 for(let step=0;step<steps&&best;step++){
  const collisions=overlapProfile(rows).pairs,active=new Set(collisions.flatMap(v=>v.slice(0,2)));
  const selected=rows.filter(p=>active.has(p[0])),center=selected[Math.floor(rng()*selected.length)];
  const delta=[1,2,3,6,12,23,45][Math.floor(rng()*7)],dx=Math.floor(rng()*3)-1,dy=Math.floor(rng()*3)-1;
  const mode=step%7,angle=rng()*2*Math.PI,rx=Math.cos(angle),ry=Math.sin(angle),pre=rng(),sideCut=rx*center[1]+ry*center[2];
  let proposed=rows.map(r=>{let p=r.slice(),s=rx*r[1]+ry*r[2];
   if(mode===0||mode===1){const t=mode===0||s<sideCut?1:-1;p[1]+=t*delta*dx;p[2]+=t*delta*dy;}
   else if(mode===2){const tx=rng()<.5,ty=rng()<.5;p[3]=r[4];p[4]=r[3];if(tx)p[1]+=r[3]-p[3];if(ty)p[2]+=r[4]-p[4];}
   else if(mode===3){const i=rng()<.5?1:2;p[i]+=rng()<.5?delta:-delta;}
   else if(mode===4){const i=s<sideCut?1:2;p[i]+=rng()<.5?1:-1;}
   else if(mode===5){p[1]+=Math.round((center[1]-r[1])*pre*.035);p[2]+=Math.round((center[2]-r[2])*pre*.035);}
   return valid(p);});
  if(mode===6){
    const order=rows.map((_,i)=>i).sort((a,b)=>rows[a][0]-rows[b][0]);
    for(let k=Math.floor(rng()*2);k+1<order.length;k+=2){const i=order[k],j=order[k+1];
      for(const [a,b]of [[i,j],[j,i]]){const v=rows[a][0],old=rows[b],w=v+Number(old[3]>old[4]);
       proposed[a]=valid([v,old[1],old[2],w,2*v+1-w]);}}
  }
  // Retain an exact manageable subproblem when the non-submodular cover
  // of the full proposal is large. Every accepted pose is checked again.
  for(let trial=0;trial<3;trial++){
    let prop=trial?proposed.map((p,i)=>rng()<.4?p:rows[i]):proposed;
    const q=optimizeFusion(side,rows.map(obj),prop.map(obj),{maxCover:trial?7:6});
    if(!q.complete){limited++;continue;}cuts+=q.cuts;
    let r=q.board.map(arr),v=q.best;
    if(v<=best&&(v<best||step%12===0)){
      for(const axis of [1,2]){const z=solveAxis(r,side,axis,8).tiles,score=overlapProfile(z).area;
        if(score<=v){r=z;v=score;}}
      if(v<best){rows=r;best=v;history.push([step,mode,trial,v]);break;}
    }
  }
 }
 return {sourceSeed:seed,side,steps,limited,cuts,history,...overlapProfile(rows),placements:rows};
}
export {localPoseFusions};