'use strict';
const {system}=require('./restoration.cjs');
function control(word,weights,alternate,filter){
 const g=system(15,word),old=Array.from({length:13},(_,i)=>i+2),status=[],states=[];
 let cut=0;for(let i=0;i<13;i++)for(let j=i+1;j<13;j++){const p=1<<old[i]|1<<old[j];states.push(g.bits[1|p]+2*g.bits[2|p]);for(let k=j+1;k<13;k++)status.push(g.bits[p|1<<old[k]]);}
 const outs=old.filter(i=>!g.bits[3|1<<i]).map(i=>i-2),z=filter.prepareCore(status.join(''),outs),pc=[0,1,1,2],w=Uint8Array.from(states,v=>pc[v]),need=Array.from({length:13},(_,i)=>z.inc[i].reduce((s,k)=>s+w[k],0));
 function verify(x){if(!x||x.length!==78)throw Error('no control assignment');if(x.some((v,i)=>pc[v]!==w[i]))throw Error('control weights');if(z.g.faces.some(([a,b,c])=>x[a]&x[b]&x[c]))throw Error('control tetrahedron');const actual=[0,1].map(j=>x.filter(v=>v>>j&1).length);if(actual.some(u=>u<43||u>44))throw Error('control root sizes');const physical=[];for(let i=0;i<15;i++)for(let j=i+1;j<15;j++)for(let k=j+1;k<15;k++){if(j===13&&k===14)physical.push(Number(!outs.includes(i)));else if(k>=13)physical.push(x[z.g.index[1<<i|1<<j]]>>(k-13)&1);else physical.push(z.g.bits[1<<i|1<<j|1<<k]);}const full=system(15,physical.join(""));if(full.points.length!==272||full.codeg[13][14]!==11)throw Error("control count");for(let a=0;a<15;a++)for(let b=a+1;b<15;b++)for(let c=b+1;c<15;c++)for(let d=c+1;d<15;d++){const m=1<<a|1<<b|1<<c|1<<d;if([a,b,c,d].every(u=>full.bits[m^1<<u]))throw Error("control K4");}return{rootColours:actual,maximumCard:272-Math.min(...full.degree)};}
 const p=weights.restoreWeights(z,null,w,w,need,100000),s=alternate.colourModel(z,null,w,w,need,100000),yes=[verify(p.answer),verify(s.answer)];
 const broken=w.slice();for(const k of z.g.faces[0])broken[k]=2;const changed=Array.from({length:13},(_,i)=>z.inc[i].reduce((s,k)=>s+broken[k],0));
 const b=weights.restoreWeights(z,null,broken,broken,changed,100000),v=alternate.colourModel(z,null,broken,broken,changed,100000);if(b.limited||v.cut||b.answer||v.answer)throw Error('forced tetrahedron accepted');return{yes,negative:[b.nodes,v.nodes],actual:[states.filter(s=>s&1).length,states.filter(s=>s&2).length]};
}
module.exports={control};
