// Coordinatewise exact progression and endpoint distributions under actual wrap.
function replay(){
  let fibers=0,tuples=0,repeated=0,strict=0,models=0;
  const mod=(a,p)=>(a%p+p)%p;
  for(const p of [3,5,7])for(let L=1;L<=5;L++)for(let q=0;q<p;q++)for(let n=1;n<=4;n++){
    let M=[],E=[];for(let i=0;i<n;i++){const b=mod(q+2*i*i,p),m=Array(p).fill(0),e=Array(p).fill(0);
      for(let j=0;j<L;j++)m[mod(b+q*j,p)]++;
      for(let a=0;a<2*L;a++)for(let d=0;d<2*L;d++)e[mod(b+q*(d-a),p)]++;
      M.push(m);E.push(e);fibers++;}
    let lhs=0,rhs=0;
    for(let mask=0;mask<p**n;mask++){
      let t=mask,mc=1,ec=1;for(let i=0;i<n;i++){const x=t%p;t=Math.floor(t/p);mc*=M[i][x];ec*=E[i][x];}
      if(mc*L**n>ec)throw Error('failure of physical distribution domination');tuples++;
      const energy=(mask*mask+11*n+q)%9;lhs+=L**n*mc*energy;rhs+=ec*energy;
      if(mc>1)repeated++;
    }
    if(lhs>rhs)throw Error('failed averaged inequality');if(lhs<rhs)strict++;models++;
  }return {fibers,tuples,repeated,strict,models};
}console.log(JSON.stringify(replay()));
