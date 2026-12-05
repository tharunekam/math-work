// Enumerate aligned positive triples and test plane equality or forced lines against exact signed premises.
export function screenPlaneAlignments(g,flags,K,first,prior){
 const {N,F,add,sub,opp,rep}=g,T=Int16Array.from(g.D),X=Array.from({length:F},()=>[]),out=Array.from({length:F},()=>[]);
 for(const[d,t] of first)T[d]=T[opp[d]]=t;
 const physicalNegative=new Uint8Array(prior.length),bit=(v,i)=>Boolean(v[i>>3]&(1<<(i&7))),set=(v,i)=>{v[i>>3]|=1<<(i&7);};
 for(let f=0;f<F;f++)for(let x=0;x<N;x++){const v=flags[f*N+x];if(v===1)X[f].push(x);else if(v===2)out[f].push(x);}
 let physicalPairs=0;
 for(let f=0;f<F;f++)for(let i=1;i<X[f].length;i++)for(let j=0;j<i;j++){
  const x=X[f][i],y=X[f][j],d=rep[sub(x,y)],s=add(x,y);physicalPairs++;
  for(const z of out[f]){const t=add(s,z),index=N*d+t;if(bit(physicalNegative,index))continue;set(physicalNegative,index);if(t){set(physicalNegative,N*rep[add(d,t)]+t);set(physicalNegative,N*rep[sub(d,t)]+t);}}
 }
 function forbidden(d,t){if(T[d]>=0&&T[d]!==t)return 'fixed';const i=d*N+t;if(bit(prior,i))return 'prior';return bit(physicalNegative,i)?'pair_and_exterior':null;}
 function alignWitness(tri){const t=add(tri[0],add(tri[1],tri[2])),axes=[...new Set(tri.map((x,i)=>rep[sub(x,tri[(i+1)%3])]))];for(const d of axes){const r=forbidden(d,t);if(r)return{d,t,r};}return null;}
 const triangles=new Map(),shifts=new Set(),identities=[],lines=new Map(),conflicts=[];let tripleCount=0,alignments=0,shared4=0,noncollinear=0,previousEq=0;
 function assess(a,b,w){if(a===b&&!w)return;const key=(a*F+b)*N+w,inv=(b*F+a)*N+opp[w],signature=Math.min(key,inv);if(shifts.has(signature))return;shifts.add(signature);
  const C=X[a].filter(x=>flags[b*N+add(x,w)]===1);if(C.length<3)return;alignments++;let witnesses=null,tri=C.slice(0,3);const fourth=C.length>=4;
  if(fourth){shared4++;}else{witnesses=alignWitness(tri);if(witnesses)noncollinear++;}
  let u=X[a].find(x=>flags[b*N+add(x,w)]===2),rev=false;if(u===undefined){u=X[b].find(x=>flags[a*N+sub(x,w)]===2);rev=true;}
  const base={from:a,to:b,shift:w,shared:C,noncollinear:witnesses};
  if(fourth||witnesses){
   if(u!==undefined){conflicts.push({...base,split:{reverse:rev,inside:u}});return;}
   let newPoint=-1;for(let z=0;z<N;z++)if(K[a*N+z]!==K[b*N+add(z,w)]){newPoint=z;break;}
   if(newPoint>=0)identities.push({...base,new_equality_at:newPoint});else previousEq++;
  }else if(u!==undefined){
   const t=add(tri[0],add(tri[1],tri[2])),axes=[...new Set(tri.map((x,i)=>rep[sub(x,tri[(i+1)%3])]))].sort((a,b)=>a-b),code=axes[0]*N+t;
   if(!lines.has(code))lines.set(code,{...base,total:t,axes,split:{reverse:rev,inside:u}});
  }
 }
 for(let f=0;f<F;f++){const points=X[f];for(let i=2;i<points.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
  const tri=[points[i],points[j],points[k]],t=add(tri[0],add(tri[1],tri[2]));if(T[rep[sub(tri[1],tri[0])]]===t)continue;
  let code=Infinity,anchors=[];for(let a=0;a<3;a++){const r=sub(tri[(a+1)%3],tri[a]),s=sub(tri[(a+2)%3],tri[a]),v=N*Math.min(r,s)+Math.max(r,s);if(v<code){code=v;anchors=[];}if(v===code)anchors.push(tri[a]);}
  let earlier=triangles.get(code);if(!earlier)triangles.set(code,earlier=[]);tripleCount++;
  for(const v of anchors)assess(f,f,sub(v,anchors[0]));
  for(const [other,origin]of earlier)for(const anchor of anchors)assess(other,f,sub(anchor,origin));
  earlier.push([f,anchors[0]]);
 }}
 return {physicalPairs,tripleCount,distinctAlignments:alignments,sharedFour:shared4,noncollinear,previousEq,identities,forcedLines:[...lines.values()],conflicts,physicalNegative};
}
