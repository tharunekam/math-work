function verifyAlternateGenerators(translation) {
  const n=13, S=[0,12,1,0], id=[1,0,0,1], minus=[12,0,0,12];
  const mul=(x,y)=>[(x[0]*y[0]+x[1]*y[2])%n,(x[0]*y[1]+x[1]*y[3])%n,
    (x[2]*y[0]+x[3]*y[2])%n,(x[2]*y[1]+x[3]*y[3])%n];
  const inv=x=>[x[3],(n-x[1])%n,(n-x[2])%n,x[0]];
  const key=x=>x.reduce((v,i)=>13*v+i,0), same=(a,b)=>key(a)===key(b);
  const power=(x,k)=>{let y=id;while(k--)y=mul(y,x);return y;};
  const g=[S,inv(S),translation,inv(translation)];
  if(!same(power(S,2),minus)||!same(power(mul(S,translation),3),minus))
    throw Error("failed original modular group relators");
  let frontier=[id],d=0;
  const distance=new Map([[key(id),0]]), sizes=[];
  while(frontier.length){
    sizes.push(frontier.length);
    const next=[];
    for(const x of frontier)for(const step of g){
      const y=mul(x,step),i=key(y);
      if(!distance.has(i)){distance.set(i,d+1);next.push(y);}
    }
    frontier=next;++d;
  }
  const signedLex=[];
  for(let a=0;a<13;a++)for(let b=0;b<13;b++)for(let c=0;c<13;c++)for(let d=0;d<13;d++){
    if(((a*d-b*c)%13+13)%13!==1)continue;
    const i=key([a,b,c,d]);if(!distance.has(i))throw Error("proper subgroup");
    signedLex.push(distance.get(i));
  }
  if(signedLex.length!==2184||distance.size!==2184)throw Error("group size");
  let ord=1;while(ord<2184&&!same(power(translation,ord),id))++ord;
  let fall=-1,valley=null;
  for(let i=0;i+1<sizes.length;++i){
    if(sizes[i]>sizes[i+1]&&fall<0)fall=i;
    if(sizes[i]<sizes[i+1]&&fall>=0){valley=[fall,i];break;}
  }
  return {modulus:13,S,translation,translation_order:ord,order:distance.size,histogram:sizes,violation:valley,
    full_distance_labels_by_lexicographic_determinant_one_matrix:signedLex.map(x=>String.fromCharCode(65+x)).join("")};
}

for (const T of [[1,1,0,1],[6,10,9,0],[7,10,9,0]]) console.log(JSON.stringify(verifyAlternateGenerators(T)));
