import {axisProfiles,rectangleCompletion} from '../straight-cut/complete-search.mjs';
import {prescribedProjection} from '../supported-profile-projection.mjs';
import {buildLineTable,projectTwoAxes} from './line-domains.mjs';
import {expandBoundary} from './search.mjs';
function searchBoundaryFrames(labels, roots, frames, options, axisProfiles, expandBoundary, buildLineTable,projectTwoAxes,cornerSearch,prescribedProjection){
 const {side,indices,cap}=options,tableCache=new Map(),projectionCache=new Map(),engineCache=new Map();const rows=[],open=[];let visited=0;
 for(const ordinal of indices){const quad=frames[ordinal],dirs=[0,1].map(a=>axisProfiles(side,labels,roots,quad,a,100000,100000));
 if(dirs.some(d=>d.total!==d.tested||d.matched!==d.kept.length))throw Error('incomplete wall order enumeration');
 const occupied=new Set(quad.flatMap(r=>roots[r].map(c=>c>>1))),interior=labels.filter((k,i)=>!occupied.has(i)),inventoryKey=interior.join(',');
 let engine=engineCache.get(inventoryKey);if(!engine){engine=prescribedProjection(side,interior,105);if(engineCache.size>12)engineCache.clear();engineCache.set(inventoryKey,engine);}
 let projectedOrders=0,projectionNodes=0,projectedOut=0;
 const kept=[[],[]],order=dirs[0].kept.length<=dirs[1].kept.length?[0,1]:[1,0];
 for(const [position,a]of order.entries()){let limit=position?300:1200;limit=options.eventCap||limit;for(const [i,p]of dirs[a].kept.entries()){projectedOrders++;const key=inventoryKey+'|'+p[2].map(z=>z.join(',')).join(';')+'|'+limit;
 if(!projectionCache.has(key)){const result=engine.run(p[2],limit,null);projectionNodes+=result.nodes;if(projectionCache.size>35000)projectionCache.clear();projectionCache.set(key,result.status==='exhausted');}
 if(projectionCache.get(key)){projectedOut++;continue;}kept[a].push([i,p]);}if(!kept[a].length)break;}
  const row={ordinal,projectedOrders,projectionNodes,projectedOut,remainingOrders:kept.map(d=>d.length),orders:dirs.map(d=>d.matched),valid:0,noLine:0,noOrigin:0,accepted:0,cornerExhausted:0,nodes:0,limits:0};rows.push(row);
 for(const [i,a]of kept[0])for(const [j,b]of kept[1]){const boundary=expandBoundary(side,labels,[a[0],a[1],b[0],b[1]]);if(!boundary)continue;row.valid++;const key=boundary.r.join(',');let table=tableCache.get(key);if(!table){table=buildLineTable(boundary.r,side);if(tableCache.size>=4)tableCache.delete(tableCache.keys().next().value);tableCache.set(key,table);}
 const projected=projectTwoAxes(side,side,boundary.p,boundary.r,table);if(!projected.feasible){if(projected.reason==='line inventory')row.noLine++;else row.noOrigin++;continue;}row.accepted++;
 const result=cornerSearch(side,side,boundary.p,boundary.r,cap,projected.allowed);row.nodes+=result.nodes;
 if(result.answer)return {rows,open,answer:result.answer,origin:[ordinal,i,j]};if(result.limit){row.limits++;open.push([ordinal,i,j]);}else row.cornerExhausted++;}
 visited++;}return {rows,open,answer:null};}
export function search(input,indices,cap=1500){const frames=[];for(const [id,q] of input.frames)frames[id]=q;return searchBoundaryFrames(input.labels,input.rootCodes,frames,{side:376,indices,cap},axisProfiles,expandBoundary,buildLineTable,projectTwoAxes,rectangleCompletion,prescribedProjection);}
