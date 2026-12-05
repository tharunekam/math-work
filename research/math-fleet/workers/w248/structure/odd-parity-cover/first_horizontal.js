function audit(n,proj) {
  const encode=(a,b,c,d)=>((a*n+b)*n+c)*n+d;
  const neg=x=>x===0?0:n-x;
  function key(a,b,c,d) {
    let x=encode(a,b,c,d);
    return proj?Math.min(x,encode(neg(a),neg(b),neg(c),neg(d))):x;
  }
  function neighbors(p){
    let d=p%n;p=Math.floor(p/n);let c=p%n;p=Math.floor(p/n);let b=p%n,a=Math.floor(p/n);
    let out=[key(b,neg(a),d,neg(c)),key(a,(a+b)%n,c,(c+d)%n),key(a,(n+b-a)%n,c,(n+d-c)%n)];
    if(!proj)out.push(key(neg(b),a,neg(d),c));
    return out;
  }
  const one=key(1,0,0,1);
  let visited=new Map([[one,0]]),front=new Map([[one,1n]]);
  for(let r=0;r<100;r++){
    let next=new Map(),horizontal=0,weighted=0n;
    for(const [x,m] of front)for(const y of neighbors(x)){
      if(front.has(y)) {horizontal++;weighted+=m*front.get(y);}
      else if(!visited.has(y))next.set(y,(next.get(y)??0n)+m);
    }
    if(horizontal){
      if(horizontal%2 || weighted%2n || r===0)throw Error('wrong orientation');
      return {r,layer:front.size,edges:horizontal/2,words:weighted.toString(),visited:visited.size};
    }
    for(const y of next.keys())visited.set(y,r+1);
    front=next;
  }
  throw Error('unreached');
}
const greatest=Number(process.argv[2]??171);
console.log('n,odd_systole,signed_layer,signed_horizontal_edges,signed_minimum_odd_words,projective_layer,projective_horizontal_edges,projective_minimum_odd_words,signed_ball,projective_ball');
for(let n=3;n<=greatest;n+=2){
  const a=audit(n,false),b=audit(n,true);
  if(a.r!==b.r)throw Error('projective and signed odd girths differ');
  console.log([n,2*a.r+1,a.layer,a.edges,a.words,b.layer,b.edges,b.words,a.visited,b.visited].join(','));
}
