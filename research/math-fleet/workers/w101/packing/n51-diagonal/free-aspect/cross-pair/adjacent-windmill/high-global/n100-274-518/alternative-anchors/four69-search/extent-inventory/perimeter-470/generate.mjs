export function makePerimeter(side,labels,random) {
 const shuffled=xs=>{const y=xs.slice();for(let i=y.length-1;i;i--){const j=(random()*(i+1))|0;[y[i],y[j]]=[y[j],y[i]];}return y;};
 const pick=(k)=>{const w=k+(random()<.5?0:1);return [k,w,2*k+1-w];};
 const largest=labels.slice().sort((a,b)=>b-a),pool=largest.slice(0,4+((random()*22)|0));
 const corners=shuffled(pool).slice(0,4).map(pick);
 const fixed=corners.map(([k,w,h],i)=>[k,i%2?side-w:0,i>=2?side-h:0,w,h]);
 const free=new Set(labels);for(const t of fixed)free.delete(t[0]);
 const ranges=[[corners[0][1],side-corners[1][1]],[corners[2][1],side-corners[3][1]],
 [corners[0][2],side-corners[2][2]],[corners[1][2],side-corners[3][2]]];
 const sequences=Array(4),sides=shuffled([0,1,2,3]);
 for(const d of sides){const gap=ranges[d][1]-ranges[d][0];if(gap<0)return null;
  const dp=Array(gap+1).fill(null);dp[0]={cost:0,parent:null};const center=35+45*random(),bias=random()*3;
  for(const k of shuffled([...free])){const weight=(.3+1.5*random())*(1+bias*Math.abs(k-center)/50);
   for(let z=gap;z>=k;z--)for(let extra=0;extra<2;extra++){const l=k+extra;if(l>z||!dp[z-l])continue;
    const prev=dp[z-l],cost=prev.cost+weight+.03*extra;if(!dp[z]||cost<dp[z].cost)dp[z]={k,l,cost,parent:prev};}
  }
  if(!dp[gap])return null;const row=[];for(let t=dp[gap];t.parent;t=t.parent){row.push([t.k,t.l]);if(!free.delete(t.k))throw Error("repeated perimeter label");}
  const tactic=(random()*4)|0;let items=shuffled(row);if(tactic===1)items.sort((a,b)=>a[0]-b[0]);if(tactic===2)items.sort((a,b)=>b[0]-a[0]);if(tactic===3){items.sort((a,b)=>a[0]-b[0]);items=items.filter((_,i)=>i%2===0).concat(items.filter((_,i)=>i%2===1).reverse());}
  sequences[d]=items;let cursor=ranges[d][0];for(const [k,l]of items){const z=2*k+1-l;
   if(d===0)fixed.push([k,cursor,0,l,z]);if(d===1)fixed.push([k,cursor,side-z,l,z]);if(d===2)fixed.push([k,0,cursor,z,l]);if(d===3)fixed.push([k,side-z,cursor,z,l]);cursor+=l;}
  if(cursor!==ranges[d][1])throw Error("bad perimeter sum");
 }
 for(let i=0;i<fixed.length;i++)for(let j=0;j<i;j++){const a=fixed[i],b=fixed[j];
  if(a[1]<b[1]+b[3]&&b[1]<a[1]+a[3]&&a[2]<b[2]+b[4]&&b[2]<a[2]+a[4])return null;}
 return{fixed,free:[...free],sequences};
}
export function maximalFreeRectangles(free,block){
 const [,x,y,w,h]=block,areas=[];
 for(const r of free){const [a,b,c,d]=r,R=a+c,T=b+d;
  if(a>=x+w||x>=R||b>=y+h||y>=T){areas.push(r);continue;}
  if(x>a)areas.push([a,b,x-a,d]);if(x+w<R)areas.push([x+w,b,R-x-w,d]);
  if(y>b)areas.push([a,b,c,y-b]);if(y+h<T)areas.push([a,y+h,c,T-y-h]);
 }
 return areas.filter((r,i)=>!areas.some((v,j)=>{if(i===j)return false;const within=v[0]<=r[0]&&v[1]<=r[1]&&r[0]+r[2]<=v[0]+v[2]&&r[1]+r[3]<=v[1]+v[3];return within&&(v[2]*v[3]>r[2]*r[3]||j<i);}));
}
export function fillPerimeter(side,seed,random,options={}){
 let free=[[0,0,side,side]];for(const t of seed.fixed)free=maximalFreeRectangles(free,t);
 const initial=free,remaining=seed.free.slice(),placed=seed.fixed.slice(),scale=options.orderNoise??18;
 const order=remaining.map(k=>[k,k+scale*random()]).sort((a,b)=>b[1]-a[1]).map(v=>v[0]),missing=[];
 for(const k of order){let best=null,bestScore=Infinity;
  for(const r of free)for(const [w,h]of [[k,k+1],[k+1,k]]){const [x,y,W,H]=r;if(W<w||H<h)continue;
   const z=Math.min(W-w,H-h),long=Math.max(W-w,H-h),mode=options.scoreMode??0;
   const score=mode===0?z+long*.06+random()*3:mode===1?(W*H-w*h)/60+random()*8:mode===2?long+z*.3+random()*4:Math.min(x+w,y+h)*.1+z+random()*7;
   if(score<bestScore){bestScore=score;best=[k,random()<.5?x:x+W-w,random()<.5?y:y+H-h,w,h];}
  }
  if(!best){missing.push(k);continue;}placed.push(best);free=maximalFreeRectangles(free,best);
 }
 const missingArea=missing.reduce((s,k)=>s+k*(k+1),0);return{placed,missing,missingArea,largestVoid:free.reduce((m,r)=>Math.max(m,r[2]*r[3]),0)};
}
export function searchPerimeters(side,labels,options={}){
 let state=options.seed??1031,random=()=>((state=(Math.imul(state,1664525)+1013904223)>>>0)/4294967296),valid=0,best=null,bestCount=null;
 let sum=0,top=[];for(let trial=0;trial<(options.trials??500);trial++){
  const p=makePerimeter(side,labels,random);if(!p)continue;valid++;
  for(let q=0;q<(options.fills??6);q++){
   const row=fillPerimeter(side,p,random,{scoreMode:q%4,orderNoise:q%3===0?2:q%3===1?14:28}),cand={trial,fill:q,perimeter:p.fixed,sequences:p.sequences,...row};
   sum++;if(!best||row.missingArea<best.missingArea)best=cand;
   if(!bestCount||row.missing.length<bestCount.missing.length||row.missing.length===bestCount.missing.length&&row.missingArea<bestCount.missingArea)bestCount=cand;
   if(row.missing.length===0)return{valid,constructions:sum,best,bestCount};
  }
 }
 return{valid,constructions:sum,best,bestCount};
}