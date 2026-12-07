function encode(n=16,central=false){
 const ids=new Map,clauses=[],stateName=(name,...xs)=>name+xs.join(',');
 function id(name,...xs){const k=stateName(name,...xs);if(!ids.has(k))ids.set(k,ids.size+1);return ids.get(k)}
 const O=(a,b,c)=>id('o',a,b,c),U=(a,c,d)=>id('u',a,c,d),V=(a,c,d)=>id('v',a,c,d),Z=(a,d,e)=>id('z',a,d,e),M=(a,d)=>id('m',a,d),put=(...xs)=>clauses.push(xs);
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)O(a,b,c);
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++){
  const g=[O(a,b,c),O(a,b,d),O(a,c,d),O(b,c,d)];

  put(-g[0],-g[3],U(a,c,d));put(g[0],g[3],V(a,c,d));
 }
 for(let a=0;a<n;a++)for(let c=a+2;c<n;c++)for(let d=c+1;d<n;d++){
  const u=U(a,c,d),v=V(a,c,d);put(-u,M(a,d));put(-v,-M(a,d));
  for(let e=d+1;e<n;e++){put(-u,-O(c,d,e));put(-v,O(c,d,e),Z(a,d,e))}
 }
 for(let a=0;a<n;a++)for(let d=a+3;d<n;d++)for(let e=d+1;e<n;e++){
  const z=Z(a,d,e);for(let b=a+1;b<e;b++)put(-z,-O(a,b,e));
  for(let f=e+1;f<n;f++)put(-z,O(d,e,f));
 }
 
 if(central){put(O(6,7,8));put(O(6,7,9));put(-O(6,8,9));put(-O(7,8,9));}
 return {vars:ids.size,clauses,ids}
}
function admissible(n=16,central=false) {
 const m=n-2, out=[];
 for(let w=0;w<1<<m;w++){
  
  if(central&&((w>>6&1)!==1||(w>>7&1)!==0))continue;
  let pos=0,neg=0,good=true;
  for(let i=0;i<m;i++){if(w>>i&1){pos++;neg=0}else{neg++;pos=0}if(pos>=3||neg>=4){good=false;break}}
  if(good)out.push(w);
 }
 return out;
}
function reverseWord(word,width){let result=0;for(let i=0;i<width;i++)result=result*2+(word>>i&1);return result;}

function encodePattern(edges, accepts, n=15){
 const C=encode(n,false), ids=new Map(C.ids),clauses=C.clauses.slice(), id=(key)=>{if(!ids.has(key))ids.set(key,ids.size+1);return ids.get(key)};
 const O=(a,b,c)=>id('o'+[a,b,c].join(',')),U=(a,c,d)=>id('u'+[a,c,d].join(',')),V=(a,c,d)=>id('v'+[a,c,d].join(',')),Z=(a,d,e)=>id('z'+[a,d,e].join(','));
 const R=(stage,b,c)=>id('reach'+[stage,b,c].join(',')),F=(k,a)=>id('flag'+[k,a].join(',')),add=(...xs)=>clauses.push(xs);
 for(let a=0;a<n;a++)for(let d=a+3;d<n;d++)for(let e=d+1;e<n;e++)add(-Z(a,d,e),R(0,d,e));
 for(const stage of accepts)for(let a=0;a<n;a++)for(let c=a+2;c<n;c++)for(let d=c+1;d<n;d++)add(-U(a,c,d),-R(stage,c,d));
 for(let k=0;k<edges.length;k++){
  const [src,dst,rule]=edges[k];
  if(rule===0){for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)add(-R(src,a,b),R(dst,a,b));continue}
  if(rule===1){
   for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
    const o=O(a,b,c);
    add(-R(src,b,c),-o,R(dst,a,c));add(-R(src,a,c),-o,R(dst,a,b));
    add(-R(src,a,b),o,R(dst,a,c));add(-R(src,a,c),o,R(dst,b,c));
   }
  }else if(rule===2){
   for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
    add(-R(src,b,c),-O(a,b,c),F(k,a));
    add(-F(k,a),O(a,b,c),R(dst,b,c));
   }
  }else if(rule===3){
   for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)add(-R(src,a,b),F(k,a));
   for(let a=0;a<n;a++)for(let c=a+2;c<n;c++)for(let d=c+1;d<n;d++)add(-F(k,a),-V(a,c,d),R(dst,c,d));
  }else throw Error('Unknown rule');
 }
 return {vars:ids.size,ids,clauses};
}


function twoStep(){return encodePattern([[0,1,2],[0,1,3],[1,2,2],[1,2,3]],[0,1,2],15)}

export {twoStep,admissible};
