'use strict';
function localCusp(j,h,delta,cap,height,opts={}){
 if(!Number.isInteger(j)||j<0||j>12||![1,2].includes(h)||![1,2].includes(delta)||h===2&&delta!==2)throw Error('cusp parameters');
 const can=v=>v.find(x=>x)<0?v.map(t=>-t):v;
 const mul=([a,b,c,d],[e,f,g,h])=>can([a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h]);
 const I=[1,0,0,1],S=[0,1,-1,0],T=[1,1,0,1],V=[1,-1,0,1],letters=[S,T,V],mat=[],index=new Map();
 function intern(x){const k=x.join();if(index.has(k))return index.get(k);const id=mat.length;index.set(k,id);mat.push(x);return id;}
 const base=intern(I),outer=intern(T),ring=[[I]],seen=new Set([I.join()]);
 for(let k=1;k<=3;k++){const next=[];for(const v of ring[k-1])for(const a of letters){const x=mul(v,a),s=x.join();if(!seen.has(s)){seen.add(s);next.push(x);}}ring.push(next);}
 const right=[],left=[],neighbor=[],three=[],allowed=[],both=[],any=[];
 const star=i=>right[i]??=( [i,...letters.map(a=>intern(mul(mat[i],a)))] );
 const shifts=i=>left[i]??=([T,V].map(a=>intern(mul(a,mat[i]))));
 const near=i=>neighbor[i]??=ring[1].concat(ring[2]).map(a=>intern(mul(mat[i],a)));
 const thirds=i=>three[i]??=ring[3].map(a=>intern(mul(mat[i],a)));
 const fixed=h===1?[base]:[base,outer],turned=fixed.map(i=>intern(mul(mat[i],S))),forbid=new Set([...fixed,...turned]);
 function legal(i){if(allowed[i]!==undefined)return allowed[i];let ok=!forbid.has(i);
  if(ok){for(let u=-2;u<=2*j+3;u++){if(delta+u<=0)continue;if(height(mul([1,u,0,1],mat[i])).projectiveHeight<delta+u){ok=false;break;}}}
  return allowed[i]=ok;
 }
 let score=0;function mark(ids,arr,d){for(const i of ids){const old=arr[i]||0;arr[i]=old+d;if(!old&&d===1)score++;if(old===1&&d===-1)score--;}}
 mark([...new Set(fixed.flatMap(star))],any,1);
 mark([...new Set([...turned,outer,...(h===1?(delta===1?[base]:[]):[intern([1,2,0,1])])])],both,1);
 const footprint=[],A=[],discovered=new Set(fixed),front=[];
 function spread(x){const more=[];for(const i of near(x))if(!discovered.has(i)&&legal(i)){discovered.add(i);more.push(i);}return more;}
 for(const x of fixed)front.push(...spread(x));
 const stats={j,h,delta,cap,withLeft:opts.withLeft!==false,visited:0,atBudget:0,exposed:0,scores:{},examples:[]};
 function exposed(){
  const shadow=new Set();for(const i of A){shadow.add(i);for(const x of near(i))shadow.add(x);}
  for(const i of [...new Set([...fixed.flatMap(star),...A.flatMap(i=>footprint[i]),...turned,outer,intern([1,2,0,1])])]){
   if(!(both[i]>0))continue;for(const p of star(i))shadow.add(p);for(const p of shifts(i))shadow.add(p);}
  return A.every(i=>thirds(i).some(p=>!shadow.has(p)));
 }
 function search(todo){stats.visited++;if(A.length===j){
  stats.atBudget++;if(!exposed())return;stats.exposed++;stats.scores[score]=(stats.scores[score]||0)+1;
  if(stats.examples.length<(opts.limit||0))stats.examples.push({score,A:A.map(i=>mat[i])});return;}
  for(let u=0;u<todo.length;u++){
   const i=todo[u],xs=footprint[i]??=[...new Set([...star(i),...(opts.withLeft===false?[]:shifts(i))])];
   mark(xs,any,1);mark(xs,both,1);A.push(i);
   if(score<=cap){const more=A.length===j?[]:spread(i);search(todo.slice(u+1).concat(more));for(const p of more)discovered.delete(p);}
   A.pop();mark(xs,both,-1);mark(xs,any,-1);
  }
 }
 if(score<=cap)search(front);return stats;
}
module.exports={localCusp};
