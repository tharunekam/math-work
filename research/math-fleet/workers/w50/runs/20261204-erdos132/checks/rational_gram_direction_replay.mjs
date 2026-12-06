function audit() {
  const out={integer_gram_coeff_range:[-2,2],projectively_irrational_triples:0,
    nonzero_relations:0,relation_pairs:0,lattice_subsets:0,noncollinear_subsets:0,
    squared_direction_checks:0,folded_card_checks:0};
  const integers=[-2,-1,0,1,2],rows=[];
  for(const u of integers)for(const v of integers)for(const w of integers)rows.push([u,v,w]);
  const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
  const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
  for(const q of rows)for(const r of rows){
    if(q[0]===0&&r[0]===0)continue;
    if(cross(q,r).every(v=>v===0))continue;
    ++out.projectively_irrational_triples;
    const solutions=rows.filter(t=>dot(q,t)===0&&dot(r,t)===0);
    for(const x of solutions)if(x.some(a=>a!==0)){
      ++out.nonzero_relations;
      for(const y of solutions){
        if(cross(x,y).some(a=>a!==0))throw Error('nonparallel rational relations');
        ++out.relation_pairs;
      }
    }
  }
  function gcd(a,b){return b===0?a:gcd(b,a%b);}
  const d=(p,q)=>{
    let x=p[0]-q[0],y=p[1]-q[1];
    if(x===0)return 'v';
    if(x<0){x=-x;y=-y;}
    const g=gcd(x,Math.abs(y));return (y/g)+'/'+(x/g);
  };
  const grid=Array.from({length:16},(_,i)=>[i%4,Math.floor(i/4)]);
  const slopes=grid.map(p=>grid.map(q=>d(p,q)));
  for(let mask=0;mask<65536;++mask){
    ++out.lattice_subsets;
    const pts=grid.map((_,i)=>i).filter(i=>(mask>>i)&1),D=new Set();
    for(let a=0;a<pts.length;++a)for(let b=a+1;b<pts.length;++b)D.add(slopes[pts[a]][pts[b]]);
    const F=new Set([...D].map(v=>v.startsWith('-')?v.slice(1):v));
    if(D.size>2*F.size)throw Error('fold count');
    ++out.folded_card_checks;
    if(D.size>1){
      ++out.noncollinear_subsets;
      if(pts.length>(D.size-1)**2)throw Error('direction inequality');
      ++out.squared_direction_checks;
    }
  }
  return out;
}
console.log(JSON.stringify(audit(),null,2));
