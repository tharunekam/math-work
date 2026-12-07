"use strict";
function tenHoleMatchings(strong=true) {
 const q=[0,0,0,1,3,7,14,23,36,54,75,102,136,171],count=new Uint8Array(8192);for(let m=1;m<8192;m++)count[m]=count[m&(m-1)]+1;
 function F(k,h){
  if(!strong)return q[k]-h;
  if(k===3)return (h?0:1)-h;
  if(k===7)return (h?23:22)-h;
  if(k===8)return Math.min(36,34+h)-h;
  if(k===9)return Math.min(54,48+2*h)-h;
  if(k===10)return [66,68,70,72,74,73,75][Math.min(h,6)]-h;
  if(k===11)return [89,92,94,96,98,100,100,101,101,102][Math.min(h,9)]-h;
  if(k===12)return Math.min(124,136-h);
  return q[k]-h;
 }
 // Vertices 0,1 are the specials; 2..6 the double vertices; 7..12 the six triple vertices.
 const V=8191,fix=[7,(1<<2)|(3<<7)],choices=[];
 for(let a=0;a<6;a++)for(let b=0;b<a;b++)for(let c=0;c<6;c++)for(let d=0;d<c;d++){
   const e=(1<<a)|(1<<b),f=(1<<c)|(1<<d);if(!(e&f)&&e<f)choices.push([e,f]);
 }
 const subsets=[],all=[3,4,5,6,2,1];for(const k of all)for(let U=0;U<=V;U++)if(count[U]===k){
  const m=count[U&3],need=161-37*k+3*k*(k-1)+(k-2)*m-(m===2?9:0);
  subsets.push([U,k,need]);
 }
 const ds=[1,1,0,0,0,0],history=[],bins={},example=[],stats={products:0,degreeValid:0,admissible:0,subsetChecks:0};
 function terminal(){
  stats.degreeValid++;const holes=fix.slice();history.forEach(([e,f],i)=>{const bit=1<<(3+i);holes.push(bit|(e<<7),bit|(f<<7));});
  if(holes.length!==10||new Set(holes).size!==10)throw Error("invalid marked incidence");
  for(const [U,k,need] of subsets){stats.subsetChecks++;let inside=0,outside=0;
   for(const t of holes){const z=t&U;if(!z)outside++;else if(t===z)inside++;}
   if(need>F(k,inside)+F(13-k,outside)){bins[k]=(bins[k]||0)+1;return;}
  }
  stats.admissible++;example.push(holes);
 }
 function grow(min){
  const left=4-history.length;if(!left){if(ds.every(x=>x===3))terminal();return;}
  for(let n=min;n<choices.length;n++){const row=choices[n],mask=row[0]|row[1];stats.products++;
   if(ds.some((d,j)=>d+(mask>>j&1)>3||d+(mask>>j&1)+left-1<3))continue;
   for(let i=0;i<6;i++)ds[i]+=mask>>i&1;history.push(row);grow(n);history.pop();
   for(let i=0;i<6;i++)ds[i]-=mask>>i&1;
  }
 }grow(0);return {choices:choices.length,stats,failAtSize:bins,examples:example};
}
function canonical(holes){
 const perm=[],used=new Set(),keys=[];
 function loop(i){if(i===6){const ms=holes.slice(2).map(t=>{let m=0;for(let j=0;j<6;j++)if(t>>7>>j&1)m|=1<<perm[j];return m;});const pairs=[];for(let j=0;j<8;j+=2)pairs.push(ms.slice(j,j+2).sort((a,b)=>a-b).map(q=>String(q).padStart(2,"0")).join("-"));keys.push(pairs.sort().join("/"));return;}for(let j=0;j<6;j++)if(!used.has(j)&&(i<2)===(j<2)){perm.push(j);used.add(j);loop(i+1);used.delete(j);perm.pop();}}
 loop(0);return keys.sort()[0];
}
function ordinaryIntervalProof(holes){
 const N=13,full=8191,pc=new Uint8Array(full+1);for(let m=1;m<=full;m++)pc[m]=pc[m&(m-1)]+1;
 const cap=(n,h)=>{switch(n){case 0:case 1:case 2:return -h;case 3:return (h?0:1)-h;case 4:return 3-h;case 5:return 7-h;case 6:return 14-h;case 7:return (h?23:22)-h;case 8:return Math.min(36,34+h)-h;case 9:return Math.min(54,48+2*h)-h;case 10:return [66,68,70,72,74,73,75][Math.min(h,6)]-h;case 11:return [89,92,94,96,98,100,100,101,101,102][Math.min(h,9)]-h;case 12:return Math.min(124,136-h);case 13:return 161;}};
 const hset=new Set(holes),vars=[],rows=[],val=new Int8Array(286).fill(-1),trace=[];
 for(let t=0;t<=full;t++)if(pc[t]===3&&!hset.has(t))vars.push(t);
 const members=(u,contains)=>vars.flatMap((t,i)=>(contains?(t&u)===u:(t&u)===t)?[i]:[]);
 for(let v=0;v<N;v++){const u=1<<v,c=holes.filter(t=>(t&u)===u).length,d=37+Number(v<2)+c;rows.push({lo:d,hi:d,vars:members(u,true),name:"degree "+u});}
 for(let p=0;p<=full;p++)if(pc[p]===2){const m=pc[p&3],c=holes.filter(t=>(t&p)===p).length,q=m===2?-1:6+m;rows.push({lo:c+q,hi:c+q,vars:members(p,true),name:"pair "+p});}
 for(let U=0;U<=full;U++){const k=pc[U];if(k<3)continue;const m=pc[U&3],inside=holes.filter(t=>(t&U)===t).length,outside=holes.filter(t=>!(t&U)).length;const required=161-37*k+3*k*(k-1)+(k-2)*m-(m===2?9:0);
 rows.push({lo:Math.max(0,inside+required-cap(13-k,outside)),hi:inside+cap(k,inside),vars:members(U,false),name:"subset "+U});}
 let progress=true;while(progress){progress=false;for(const [index,row]of rows.entries()){let yes=0,unk=0;for(const q of row.vars){if(val[q]===1)yes++;else if(val[q]<0)unk++;}if(yes>row.hi||yes+unk<row.lo){trace.push({row:index,kind:"conflict",yes,unk,lo:row.lo,hi:row.hi});return {conflict:true,at:row.name,rows:rows.length,fixed:vars.filter((_,i)=>val[i]>=0).length,trace};}if(unk&&(yes===row.hi||yes+unk===row.lo)){const v=Number(yes+unk===row.lo),forced=[];for(const q of row.vars)if(val[q]===-1){val[q]=v;forced.push(vars[q]);}trace.push({row:index,kind:"force",value:v,triples:forced});progress=true;}}}
 return {conflict:false,rows:rows.length,fixed:vars.filter((_,i)=>val[i]>=0).length,trace};
}
const assert=require("node:assert/strict");
function replay(){const a=tenHoleMatchings(true),iso=new Map();for(const h of a.examples){const k=canonical(h);if(!iso.has(k))iso.set(k,{h,n:0});iso.get(k).n++;}assert.equal(a.stats.degreeValid,1620);assert.equal(a.stats.admissible,132);assert.equal(iso.size,4);for(const [key,p]of iso){const r=ordinaryIntervalProof(p.h);assert.equal(r.conflict,true);console.log(JSON.stringify({key,multiplicity:p.n,firstConflict:r.at,fixed:r.fixed}));}return a.stats;}
if(require.main===module)console.log(JSON.stringify(replay()));
module.exports={tenHoleMatchings,canonical,ordinaryIntervalProof,replay};
