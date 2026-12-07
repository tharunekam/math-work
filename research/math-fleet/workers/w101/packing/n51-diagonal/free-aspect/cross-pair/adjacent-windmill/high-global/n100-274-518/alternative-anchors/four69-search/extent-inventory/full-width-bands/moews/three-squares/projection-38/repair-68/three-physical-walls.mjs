import {prescribedProjection} from '../../projection-34/four-wall/supported-profile-projection.mjs';
import {rectangleCompletion} from '../../projection-34/four-wall/straight-cut/complete-search.mjs';
import {buildLineTable,projectTwoAxes} from '../../projection-34/four-wall/joint-line-domains/line-domains.mjs';
function alteredWalls(side,labels,old,drop=1){const before=new Set(old),added=labels.filter(k=>!before.has(k)),out=[];
 function fill(list,sum,idx){if(sum>side)return;if(sum+list.length>=side)out.push([...list].sort((a,b)=>a-b));for(let j=idx;j<added.length&&sum+added[j]<=side;j++)fill([...list,added[j]],sum+added[j],j+1);}
 function keep(i,lost,current){if(i===old.length){if(lost===drop)fill(current,current.reduce((s,k)=>s+k,0),0);return;}keep(i+1,lost,[...current,old[i]]);if(lost<drop)keep(i+1,lost+1,current);}
 keep(0,0,[]);return out;}
function completeThreeWalls(side,labels,faces,items,options,helpers){
 const {prescribedProjection,buildLineTable,projectTwoAxes,rectangleCompletion}=helpers;
 function orientations(labelsOnWall,a){const list=[];function choose(i,span,cs){if(i===labelsOnWall.length){if(span===side)list.push(cs);return;}
 const k=labelsOnWall[i],j=labels.indexOf(k);for(let e=0;e<2;e++)choose(i+1,span+(a===2?k+e:k+1-e),[...cs,2*j+e]);}choose(0,0,[]);return list;}
 function perms(a){if(!a.length)return [[]];return a.flatMap((c,i)=>perms(a.filter((_,j)=>i!==j)).map(r=>[c,...r]));}
 const da=faces.map(orientations),fixed=new Set(faces.flat()),remaining=labels.filter(k=>!fixed.has(k)),engine=prescribedProjection(side,remaining,105),table=buildLineTable(remaining,side),cache=new Map(),out={orderedCases:0,incompatible:0,projectionClosed:0,projectionNodes:0,domainClosed:0,physicalClosed:0,physicalNodes:0,open:[],answer:null};
 for(const ordinal of items){const [li,ri,bi,order]=ordinal,left=da[0][li],right=da[1][ri],bottom=da[2][bi],lc=left.find(z=>bottom.includes(z)),rc=right.find(z=>bottom.includes(z));if(lc===undefined||rc===undefined)throw Error('corner orientation');
 const bface=[lc,...perms(bottom.filter(z=>z!==lc&&z!==rc))[order],rc],lf=perms(left.filter(c=>c!==lc)).map(p=>[lc,...p]),rf=perms(right.filter(c=>c!==rc)).map(p=>[rc,...p]);
 for(const [i,a]of lf.entries())for(const [j,b]of rf.entries()){if(options.selected&&!options.selected.has([...ordinal,i,j].join(',')))continue;
  const pos=new Map();let valid=true;function add(t){if(pos.has(t[0])){if(pos.get(t[0]).some((x,i)=>x!==t[i]))valid=false;return;}for(const [,x,y,w,h]of pos.values())if(t[1]<x+w&&x<t[1]+t[3]&&t[2]<y+h&&y<t[2]+t[4]){valid=false;return;}pos.set(t[0],t);}
  for(const [wall,seq]of[a,b,bface].entries()){let at=0;for(const c of seq){const k=labels[c>>1],w=k+c%2,h=k+1-c%2;add([k,wall===0?0:wall===1?side-w:at,wall===2?0:at,w,h]);at+=wall===2?w:h;}}
  out.orderedCases++;if(!valid){out.incompatible++;continue;}const placements=[...pos.values()],need=new Int16Array(side).fill(side);for(const[,x,y,w,h]of placements){for(let z=y;z<y+h;z++)need[z]-=w;}
  const events=[];for(let z=0;z<side;z++)if(!z||need[z]!==need[z-1])events.push([z,need[z]]);events.push([side,0]);const tag=events.map(p=>p.join(',')).join(';');if(!cache.has(tag)){const projection=engine.run(events,options.profileCap||250);out.projectionNodes+=projection.nodes;cache.set(tag,projection.status==='exhausted');}if(cache.get(tag)){out.projectionClosed++;continue;}
  const projected=projectTwoAxes(side,side,placements,remaining,table);if(!projected.feasible){out.domainClosed++;continue;}
  const g=rectangleCompletion(side,side,placements,remaining,options.cap,projected.allowed);out.physicalNodes+=g.nodes;if(g.answer){out.answer=g.answer;out.winningOrdinal=[...ordinal,i,j];return out;}if(g.limit)out.open.push([...ordinal,i,j]);else out.physicalClosed++;}}
 return out;}
export function check(side,labels,faces,items,options){return completeThreeWalls(side,labels,faces,items,options,{prescribedProjection,rectangleCompletion,buildLineTable,projectTwoAxes});}
export {alteredWalls};
