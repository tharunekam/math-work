function verify(){
  const p=[1,3,9,27];
  const add=(a,b,k=1)=>p.reduce((z,q)=>z+q*((Math.floor(a/q)%3+k*(Math.floor(b/q)%3))%3),0);
  const norm=a=>Math.min(a,add(0,a,2));
  const sec=(a,b)=>[norm(add(a,b)),norm(add(a,b,2))];
  const P=Array.from({length:80},(_,i)=>i+1).filter(x=>norm(x)===x);
  const caps=[];
  function grow(A,i){if(A.length===10){caps.push(A);return;}for(;i<P.length;i++){const x=P[i];if(A.includes(x)||A.some((a,j)=>A.slice(j+1).some(b=>sec(a,b).includes(x))))continue;grow([...A,x],i+1);}}
  grow(p,0);
  const rows=[];
  for(const A of caps){
    const partners=new Map();
    for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)for(const d of sec(A[i],A[j])){
      if(A.includes(d))throw Error("not a cap");if(!partners.has(d))partners.set(d,new Map());
      const f=partners.get(d);if(f.has(i)||f.has(j))throw Error("duplicate partner");f.set(i,j);f.set(j,i);
    }
    if(partners.size!==30||[...partners.values()].some(f=>f.size!==6))throw Error("not three secants");
    let offsets=0,compatible=0,noncollinear=0;
    function transfer(M,d){const f=partners.get(norm(d));if(!f||M.some(i=>!f.has(i)))return null;
      const excluded=M.map(i=>f.get(i));return [...f.keys()].filter(i=>!excluded.includes(i)).sort((a,b)=>a-b);}
    for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)for(let k=j+1;k<10;k++){
      const M=[i,j,k],cand=[];
      for(let t=1;t<81;t++){const N=transfer(M,t);if(N)cand.push([t,N]);}
      if(cand.length!==10)throw Error("unexpected candidate count");offsets+=cand.length;
      for(let x=0;x<cand.length;x++)for(let y=x+1;y<cand.length;y++){
        const [t,N]=cand[x],[u,Q]=cand[y],expected=transfer(N,add(u,t,2));
        if(expected&&expected.join(",")===Q.join(",")){compatible++;if(add(t,u)!==0)noncollinear++;}
      }
    }
    if(offsets!==1200||compatible!==240||noncollinear!==0)throw Error("unexpected census");
    rows.push({cap:A,offsets,compatible,noncollinear});
  }
  if(rows.length!==24)throw Error("normalization count");
  return {caps:24,missing_triples:2880,offsets:28800,compatible_pairs:5760,noncollinear:0,rows};
}
console.log(JSON.stringify(verify(),null,2));
