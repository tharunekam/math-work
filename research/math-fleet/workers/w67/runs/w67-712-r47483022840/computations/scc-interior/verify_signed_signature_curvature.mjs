function circuit(labels){const vectors=labels.map(t=>[1,2,4].map(k=>t&k?1:0)),out=[];const det=(u,v,w)=>u[0]*(v[1]*w[2]-v[2]*w[1])-u[1]*(v[0]*w[2]-v[2]*w[0])+u[2]*(v[0]*w[1]-v[1]*w[0]);const n=labels.length;for(let mask=1;mask<(1<<n);mask++){const idx=Array.from({length:n},(_,i)=>i).filter(i=>mask&(1<<i));if(idx.length<3||idx.length>4)continue;const a=idx.map(i=>vectors[i]);let z=[];if(idx.length===3){for(let u=0;u<3&&!z.length;u++)for(let v=u+1;v<3&&!z.length;v++){const minor=(b,c)=>b[u]*c[v]-b[v]*c[u];const q=[minor(a[1],a[2]),-minor(a[0],a[2]),minor(a[0],a[1])];if(q.some(x=>x))z=q;}if(!z.every(x=>x)||[0,1,2].some(i=>z.reduce((s,v,j)=>s+v*a[j][i],0)))continue;}else{z=a.map((_,j)=>(j%2?-1:1)*det(...a.filter((v,k)=>j!==k)));if(!z.every(x=>x))continue;}let pairs=[];for(let j=1;j<z.length;j++)for(let k=0;k<j;k++)if(z[j]*z[k]>0)pairs.push([idx[k],idx[j]]);if(!pairs.length)throw Error('uncovered dependence');out.push({idx,z,pairs});}return out}
const labels=[1,2,3,4,5,6,7], C=circuit(labels);
const support=idx=>idx.reduce((m,i)=>m|(1<<i),0);
const sign=x=>x>0?1:x<0?-1:0;
const actual=new Map(C.map(c=>[support(c.idx),c]));
let checkedVectors=0,independentSigned=0;
for(let mask=1;mask<128;mask++){
 const ids=labels.flatMap((t,i)=>mask&(1<<i)?[i]:[]);if(ids.length<2||ids.length>4)continue;
 let relation=null;
 function brute(z){
   if(z.length<ids.length){for(let x of [-2,-1,1,2])brute(z.concat(x));return;}
   checkedVectors++;
   if([0,1,2].every(k=>z.reduce((s,v,j)=>s+v*((labels[ids[j]]>>k)&1),0)===0)){
    if(!relation)relation=z.slice();
   }
 }
 brute([]);
 const proper=[...actual.keys()].some(m=>m!==mask&&(m&mask)===m);
 let entry=actual.get(mask);
 if((!!relation&&!proper)!==!!entry)throw Error('independent signed catalogue disagrees');
 if(entry){
  const orient=sign(relation[0]*entry.z[0]);
  if(relation.some((v,i)=>sign(v)!==orient*sign(entry.z[i])))throw Error('wrong circuit sign');
  independentSigned++;
 }
}
if(C.length!==17)throw Error('full Boolean-cube catalogue');
let markedModels=0,highSets=0,commonCases=0,groups=[];
for(let U=1;U<128;U++){
 const cnt=Array(8).fill(0);
 for(let H=U;;H=(H-1)&U){
  markedModels++;
  const hit=C.some(c=>(support(c.idx)&U)===support(c.idx)&&
   c.pairs.every(([i,j])=>(H&(1<<i))&&(H&(1<<j))));
  if(!hit){
   highSets++;
   if((U&116)===116){
    // Labels 3,5,6,7 correspond to bits 4+16+32+64.
    let common=7;for(let i=0;i<7;i++)if(H&(1<<i))common&=labels[i];
    if(!common)throw Error('common predecessor absent');commonCases++;
   }
   cnt[H.toString(2).replaceAll('0','').length]++;
  }
  if(!H)break;
 }
 groups.push([U,cnt]);
}
console.log(JSON.stringify({circuits:C.map(c=>({labels:c.idx.map(i=>labels[i]),coefficients:c.z,
 sameSign:c.pairs.map(p=>p.map(i=>labels[i]))})),checkedVectors,independentSigned,markedModels,highSets,commonCases,groups}));
