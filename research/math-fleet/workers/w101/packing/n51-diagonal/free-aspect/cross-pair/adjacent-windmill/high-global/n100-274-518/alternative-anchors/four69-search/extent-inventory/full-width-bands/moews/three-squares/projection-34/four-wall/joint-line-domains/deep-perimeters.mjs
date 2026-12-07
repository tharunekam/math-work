import {axisProfiles,rectangleCompletion} from '../straight-cut/complete-search.mjs';
import {expandBoundary} from './search.mjs';
import {constrainRectangleDomains} from './forced-origins.mjs';
import {buildLineTable,projectTwoAxes} from './line-domains.mjs';
function refinePerimeters(side,labels,roots,frames,selected,cap,helpers){
 const {axisProfiles,expandBoundary,buildLineTable,projectTwoAxes,constrainRectangleDomains,rectangleCompletion}=helpers;
 const tables=new Map(),byFrame=new Map(),results=[];for(const [id,i,j] of selected){const Q=frames[id];
 if(!byFrame.has(id))byFrame.set(id,[0,1].map(a=>axisProfiles(side,labels,roots,Q,a,100000,100000).kept));
 const dirs=byFrame.get(id),l=dirs[0][i],r=dirs[1][j],p=expandBoundary(side,labels,[l[0],l[1],r[0],r[1]]);
 const name=p.r.join(',');if(!tables.has(name))tables.set(name,buildLineTable(p.r,side));const table=tables.get(name);
 const one=projectTwoAxes(side,side,p.p,p.r,table);if(!one.feasible){results.push([id,i,j,one.reason,0]);continue;}
 const deep=constrainRectangleDomains(side,side,p.p,p.r,one,table,16);if(!deep.feasible){results.push([id,i,j,deep.reason,deep.stats]);continue;}
 const g=rectangleCompletion(side,side,p.p,p.r,cap,deep.allowed);results.push([id,i,j,g.answer?"solution":g.limit?"limit":"exhausted",g.nodes,deep.stats]);if(g.answer)return {results,answer:g.answer};}return {results,answer:null};}
export function refine(input,selected,cap=50000){const frames=[];for(const [id,q] of input.frames)frames[id]=q;return refinePerimeters(376,input.labels,input.rootCodes,frames,selected,cap,{axisProfiles,expandBoundary,buildLineTable,projectTwoAxes,constrainRectangleDomains,rectangleCompletion});}
