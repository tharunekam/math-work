import {prescribedProjection} from '../../projection-34/four-wall/supported-profile-projection.mjs';
import {recoverRect} from '../../projection-34/four-wall/central-slab/coupled-full-square.mjs';
function threeWalls(side,labels,faceLabels,options,makeEngine,recover){
 function choices(ks,horizontal){const out=[];function rec(index,length,codes){if(index===ks.length){if(length===side)out.push(codes);return;}
  const k=ks[index],i=labels.indexOf(k);for(let rot=0;rot<2;rot++){const w=k+rot,h=k+1-rot;rec(index+1,length+(horizontal?w:h),[...codes,2*i+rot]);}}
 rec(0,0,[]);return out;}
 function orders(items){if(!items.length)return [[]];return items.flatMap((c,i)=>orders(items.filter((_,j)=>j!==i)).map(rest=>[c,...rest]));}
 const [left,right,bottom]=faceLabels,dirs=[choices(left,false),choices(right,false),choices(bottom,true)];
 if(left.some(k=>right.includes(k)))throw Error('opposite walls share a tile');
 const bottomLeft=left.filter(k=>bottom.includes(k)),bottomRight=right.filter(k=>bottom.includes(k));if(bottomLeft.length!==1||bottomRight.length!==1)throw Error("need two unique corners");
 const lidx=labels.indexOf(bottomLeft[0]),ridx=labels.indexOf(bottomRight[0]),fixed=new Set(faceLabels.flat()),free=labels.filter(k=>!fixed.has(k)),engine=makeEngine(side,free,105),id=free.map(k=>labels.indexOf(k));
 const out={faceLabels,orientedInventoryCounts:dirs.map(d=>d.length),orderingCases:0,exhausted:0,nodes:0,projections:0,physicalNodes:0,open:[],physicalLimits:[],answer:null};
 for(const [li,l]of dirs[0].entries())for(const [ri,r]of dirs[1].entries())for(const [bi,b]of dirs[2].entries()){
  const lc=l.find(c=>c>>1===lidx),rc=r.find(c=>c>>1===ridx);if(!b.includes(lc)||!b.includes(rc))continue;
  const mid=b.filter(c=>c!==lc&&c!==rc);for(const [order,m]of orders(mid).entries()){
   const ordinal=[li,ri,bi,order];if(options.selected&&!options.selected.has(ordinal.join(',')))continue;
   const seq=[lc,...m,rc],placed=[...l.map(c=>[0,c]),...r.map(c=>[side-labels[c>>1]-(c%2),c])];let at=0;
   for(const c of seq){if(c!==lc&&c!==rc)placed.push([at,c]);at+=labels[c>>1]+(c%2);}
   const need=new Int32Array(side).fill(side);for(const [x,c]of placed){const k=labels[c>>1],w=k+c%2,h=k+1-c%2;for(let j=x;j<x+w;j++)need[j]-=h;}
   out.orderingCases++;if(need.some(z=>z<0)){out.exhausted++;continue;}
   const events=[];for(let x=0;x<side;x++)if(x===0||need[x]!==need[x-1])events.push([x,need[x]]);events.push([side,0]);
   let physicalLimit=false;const res=engine.run(events,options.cap,(profile)=>{const trace=placed.map(([x,c])=>[x,[c]]).concat(profile.map(([x,cs])=>[x,cs.map(c=>2*id[c>>1]+c%2)]));const g=recover(side,side,labels,trace,options.geometryCap);out.physicalNodes+=g.nodes;physicalLimit||=g.limited;if(g.answer){out.answer=g.answer;out.winningOrdinal=ordinal;return true;}return false;});
   out.nodes+=res.nodes;out.projections+=res.projections;if(physicalLimit)out.physicalLimits.push(ordinal);
   if(res.status==='limit')out.open.push(ordinal);else if(res.status==='exhausted'&&!physicalLimit)out.exhausted++;if(out.answer)return out;}}
 return out;}
function thirdWallControl(s,rows){
 const L=rows.map(t=>t[0]).sort((a,b)=>a-b),walls=[0,1,2].map(a=>rows.filter(t=>a===0?t[1]===0:a===1?t[1]+t[3]===s:t[2]===0).sort((x,y)=>x[0]-y[0])),faces=walls.map(a=>a.map(t=>t[0])),ords=[];
 for(let a=0;a<3;a++){let count=0,index=-1;function scan(i,sum,matched){if(i===walls[a].length){if(sum===s){if(matched)index=count;count++;}return;}let t=walls[a][i],k=t[0];for(let rot=0;rot<2;rot++)scan(i+1,sum+(a===2?k+rot:k+1-rot),matched&&t[3]===k+rot);}scan(0,0,true);ords.push(index);}
 const bottom=walls[2].slice().sort((a,b)=>a[1]-b[1]),expected=bottom.slice(1,-1).map(q=>q[0]),mid=expected.slice().sort((a,b)=>a-b);let index=-1,count=0;
 function perm(xs,seq){if(!xs.length){if(seq.every((v,i)=>v===expected[i]))index=count;count++;return;}xs.forEach((x,i)=>perm(xs.filter((_,j)=>j!==i),[...seq,x]));}perm(mid,[]);ords.push(index);
 if(ords.includes(-1))throw Error('true physical orientation unindexed');return{L,faces,ords};}
export function search(side,labels,faces,options){return threeWalls(side,labels,faces,options,prescribedProjection,recoverRect);}
export {thirdWallControl};
