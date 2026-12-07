import {axisProfiles,rectangleCompletion} from '../straight-cut/complete-search.mjs';
import {buildLineTable,projectTwoAxes} from './line-domains.mjs';

function expandBoundary(S,L,edges) {const chosen=new Map(),p=[];for(let wall=0;wall<4;wall++){let tangential=0;for(const c of edges[wall]){const i=c>>1,k=L[i],w=k+c%2,h=2*k+1-w;const t=wall<2?[k,wall?S-w:0,tangential,w,h]:[k,tangential,wall===3?S-w:0,h,w];tangential+=h;
  const old=chosen.get(k);if(old){if(old.some((v,j)=>v!==t[j]))return null;continue;}const[,x,y,W,H]=t;if(p.some(([,a,b,A,B])=>x<a+A&&a<x+W&&y<b+B&&b<y+H))return null;chosen.set(k,t);p.push(t);}if(tangential!==S)throw Error("boundary span");}
 return{p,r:L.filter(k=>!chosen.has(k))};}


function searchBoundaryFrames(labels, roots, frames, options, axisProfiles, expandBoundary, buildLineTable,projectTwoAxes,cornerSearch){
 const {side,indices,cap}=options,tableCache=new Map();const rows=[],open=[];let visited=0;
 for(const ordinal of indices){const quad=frames[ordinal],dirs=[0,1].map(a=>axisProfiles(side,labels,roots,quad,a,100000,100000));
 if(dirs.some(d=>d.total!==d.tested||d.matched!==d.kept.length))throw Error('incomplete wall order enumeration');
 const row={ordinal,orders:dirs.map(d=>d.matched),valid:0,noLine:0,noOrigin:0,accepted:0,cornerExhausted:0,nodes:0,limits:0};rows.push(row);
 for(const [i,a]of dirs[0].kept.entries())for(const [j,b]of dirs[1].kept.entries()){const boundary=expandBoundary(side,labels,[a[0],a[1],b[0],b[1]]);if(!boundary)continue;row.valid++;const key=boundary.r.join(',');let table=tableCache.get(key);if(!table){table=buildLineTable(boundary.r,side);if(tableCache.size>=4)tableCache.delete(tableCache.keys().next().value);tableCache.set(key,table);}
 const projected=projectTwoAxes(side,side,boundary.p,boundary.r,table);if(!projected.feasible){if(projected.reason==='line inventory')row.noLine++;else row.noOrigin++;continue;}row.accepted++;
 const result=cornerSearch(side,side,boundary.p,boundary.r,cap,projected.allowed);row.nodes+=result.nodes;
 if(result.answer)return {rows,open,answer:result.answer,origin:[ordinal,i,j]};if(result.limit){row.limits++;open.push([ordinal,i,j]);}else row.cornerExhausted++;}
 visited++;}return {rows,open,answer:null};}
export function search(input, indices, cap=1000){
 const frames=[];for(const [id,q] of input.frames)frames[id]=q;
 return searchBoundaryFrames(input.labels,input.rootCodes,frames,{side:376,indices,cap},axisProfiles,expandBoundary,buildLineTable,projectTwoAxes,rectangleCompletion);
}
export {expandBoundary};
