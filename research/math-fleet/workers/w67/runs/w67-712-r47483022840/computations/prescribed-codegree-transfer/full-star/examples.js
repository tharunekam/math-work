"use strict";
function construct(classes){
 const old=classes.length,n=old+2,F=new Set,core=[];
 const edge=(a,b,c)=>(1<<a)|(1<<b)|(1<<c);
 function red(i,j){const x=classes[i],y=classes[j];
   if(x===y)return x===2;return Math.min(x,y)===1||Math.max(x,y)===1;}
 function ordinary(i,j,k){const cols=[classes[i],classes[j],classes[k]],count=[0,0,0];for(const a of cols)count[a]++;return count.every(x=>x===1)||count.some((x,a)=>x===2&&count[(a+1)%3]===1);}
 for(let i=0;i<old;i++){F.add(edge(0,1,i+2));
   for(let j=i+1;j<old;j++){F.add(edge(red(i,j)?0:1,i+2,j+2));for(let k=j+1;k<old;k++)if(ordinary(i,j,k)){F.add(edge(i+2,j+2,k+2));core.push(edge(i,j,k));if(red(i,j)===red(i,k)&&red(i,j)===red(j,k))throw Error("monochromatic ordinary triple");}}}
 let checked=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){checked++;if(F.has(edge(a,b,c))&&F.has(edge(a,b,d))&&F.has(edge(a,c,d))&&F.has(edge(b,c,d)))throw Error("ordinary tetrahedron");}
 if(F.size!==core.length+old*(old+1)/2)throw Error("cardinality");
 return {n,old,classes:classes.join(""),core:core.length,edges:F.size,quadruples:checked,words:[...F].sort((a,b)=>a-b)};
}
function verify(){
 const known=[0,0,0,1,3,7,14,23,36,54,75,102,136,174,220];
 return Array.from({length:11},(_,i)=>i+4).map(m=>{let found;const floor=Math.floor(m/3);for(let a=floor;a<=floor+1;a++)for(let b=floor;b<=floor+1;b++){
   const c=m-a-b;if(c<floor||c>floor+1)continue;const ex=construct([...Array(a).fill(0),...Array(b).fill(1),...Array(c).fill(2)]);if(ex.core===known[m]){found=ex;break;}}
   if(!found)throw Error("missing extremal core at order "+m);return found;});
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(verify()));
