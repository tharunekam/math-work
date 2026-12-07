import { rectanglePanelIndex } from "./panel-splices.mjs";
function compoundPanels(geometry,known,limit) {
 const index=rectanglePanelIndex(geometry,limit),T=limit*(limit+1)*(limit+2)/3,ceil=Math.floor(Math.sqrt(T));
 const pools=new Map,needed=new Set(index.slots.map(v=>v[0])),base=new Map,shape=(a,b)=>Math.min(a,b)+'x'+Math.max(a,b);
 const srcGeo=new Map;for(const [h,s,t] of geometry)if(!srcGeo.has(h))srcGeo.set(h,t);
 const end=(h,y)=>y.toString(16);
 function orient(rs,w,d){const [m,x,y,a,b]=rs,ts=m==='unit'?[[x,0,0,a,b]]:srcGeo.get(m).filter(t=>t[1]>=x&&t[2]>=y&&t[1]+t[3]<=x+a&&t[2]+t[4]<=y+b).map(([k,i,j,W,H])=>[k,i-x,j-y,W,H]);return a===w?ts:ts.map(([k,i,j,W,H])=>[k,j,i,H,W]);}
 function emit(row,W,D){const [p,q,w,h1,h2]=row;let a=orient(p,w,h1),b=orient(q,w,h2).map(([k,x,y,W,H])=>[k,x,y+h1,W,H]),r=[...a,...b];return w===W?r:r.map(([k,x,y,U,V])=>[k,y,x,V,U]);}
 for(let k=1;k<=limit;k++){const sh=shape(k,k+1);if(!index.shapes.has(sh))index.shapes.set(sh,new Map);const panel=index.shapes.get(sh),b=1n<<BigInt(k-1);if(!panel.has(b))panel.set(b,['unit',k,0,k,k+1]);}
 function include(w,d,bit,rs){if(!pools.has(w))pools.set(w,[]);pools.get(w).push([d,bit,rs]);}
 for(const [sh,alternatives] of index.shapes){const [w,d]=sh.split('x').map(Number);for(const [bit,rs] of alternatives){include(w,d,bit,rs);if(w!==d)include(d,w,bit,rs);}}
 const made=new Map,stats={pairTrials:0,distinctDisjointTargets:0,duplicatePanel:0,physicalSizes:0,splices:0};
 for(const [w,v] of pools)for(let i=0;i<v.length;i++)for(let j=i+1;j<v.length;j++){stats.pairTrials++;const [a,m,p]=v[i],[b,n,q]=v[j],h=a+b;
  if(h>ceil||m&n)continue;const sh=shape(w,h),sq=w===h&&w%2===0;if(!sq&&!needed.has(sh))continue;
  const mask=m|n;if(index.shapes.get(sh)?.has(mask)){stats.duplicatePanel++;continue;}
  let alts=made.get(sh);if(!alts)made.set(sh,alts=new Map);if(!alts.has(mask)){alts.set(mask,[p,q,w,a,b]);stats.distinctDisjointTargets++;}}
 const rows=new Map;
 for(const [sh,v] of made){const [w,d]=sh.split('x').map(Number);if(w!==d)continue;for(const [mask,rec] of v){if(known.has(mask))continue;rows.set(mask.toString(16),[mask.toString(16),w,null,rec]);}}
 for(const [sh,kept,pre,slot,side] of index.slots){let options=made.get(sh);if(!options)continue;
  for(const [newmask,rec] of options){if(kept&newmask||newmask===pre)continue;stats.splices++;const m=newmask|kept,h=m.toString(16);if(known.has(m)||rows.has(h))continue;rows.set(h,[h,side,slot,rec]);}}
 const coordinates=[];for(const [h,s,slot,rec] of rows.values()){if(!slot){coordinates.push([h,s,emit(rec,s,s)]);continue;}const [base,x,y,w,d]=slot,newTs=srcGeo.get(base).filter(t=>!(t[1]>=x&&t[2]>=y&&t[1]+t[3]<=x+w&&t[2]+t[4]<=y+d));const fill=emit(rec,w,d).map(([k,i,j,U,V])=>[k,x+i,y+j,U,V]);coordinates.push([h,s,[...newTs,...fill]]);}
 return {counts:index.counts,stats,shapeCount:made.size,rows:[...rows.values()],coordinates};
}
export { compoundPanels };
