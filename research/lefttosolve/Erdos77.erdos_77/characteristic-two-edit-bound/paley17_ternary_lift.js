'use strict';
function paleyTernaryLift(precision) {
  const n=17, size=13, firstDiagonal=[2,2,2,0,1,2,1,1,0,0,1,0,0,0,0,0,0];
  const residues = new Set(Array.from({length:8},(_,i)=>(i+1)**2%17));
  const adj=(i,j)=>residues.has((i-j+17)%17) ? 1n : 0n;
  const seq=n=>Array.from({length:n},(_,i)=>i);
  const mod=(a,m)=>(a%m+m)%m;
  const inv=(a,m)=>{let r=m,s=mod(a,m),v=0n,w=1n;while(s){const q=r/s;[r,s]=[s,r-q*s];[v,w]=[w,v-q*w];}if(r!==1n)throw Error('nonunit');return mod(v,m);};
  const inverse=(a,m)=>{
    const n=a.length,b=a.map((row,i)=>row.concat(seq(n).map(j=>BigInt(i===j))));
    for(let j=0;j<n;j++){
      const pivot=b.findIndex((row,i)=>i>=j&&mod(row[j],3n)!==0n);
      if(pivot<0)throw Error('singular unit minor');
      [b[j],b[pivot]]=[b[pivot],b[j]];const scale=inv(b[j][j],m);
      b[j]=b[j].map(t=>mod(t*scale,m));
      for(let i=0;i<n;i++)if(i!==j){const t=b[i][j];b[i]=b[i].map((x,k)=>mod(x-t*b[j][k],m));}
    }
    return b.map(r=>r.slice(n));
  };
  const dot=(a,b)=>a.reduce((v,x,i)=>v+x*b[i],0n);
  const schur=(diag,m)=>{
    const a=seq(n).map(i=>seq(n).map(j=>i===j?diag[i]:adj(i,j)));
    const P=seq(size).map(i=>a[i].slice(0,size)), Q=inverse(P,m), z=[];
    for(let j=size;j<n;j++)z.push(Q.map(row=>mod(dot(row,a[j].slice(0,size)),m)));
    const S=z.map((_,i)=>z.map((col,j)=>mod(a[size+i][size+j]-dot(a[size+i].slice(0,size),col),m)));
    const K=z.map((col,i)=>col.map(x=>mod(-x,m)).concat(seq(n-size).map(j=>BigInt(i===j))));
    for(let j=0;j<n-size;j++)for(let i=0;i<n;i++)if(mod(dot(a[i],K[j]),m)!==(i<size?0n:S[i-size][j]))throw Error('Schur identity');
    return {S,K};
  };
  const flat=S=>S.flatMap((row,i)=>row.slice(i));
  let diag=firstDiagonal.map(BigInt), q=3n;
  const {K,S}=schur(diag,q);if(flat(S).some(x=>x!==0n))throw Error('rank 13 fails modulo three');
  const phi=K.flatMap((v,i)=>K.slice(i).map(w=>v.map((x,t)=>mod(x*w[t],3n))));
  const fix=inverse(phi.map(row=>row.slice(0,10)),3n);
  const witnesses=[];
  for(let h=1;h<precision;h++){
    const old=diag.slice(), next=q*3n, err=flat(schur(diag,next).S);
    if(err.some(x=>x%q!==0n))throw Error('incompatible initial residue');
    const rhs=err.map(x=>mod(-x/q,3n)), digits=fix.map(row=>mod(dot(row,rhs),3n));
    diag=diag.map((x,j)=>x+q*(digits[j]||0n));
    if(diag.some((x,i)=>mod(x,q)!==old[i])||flat(schur(diag,next).S).some(x=>x!==0n))throw Error('lift failed');
    q=next;
    if([2,4,8,16,32,64,128].includes(h+1))witnesses.push({power:h+1,modulus:q.toString(),diagonal:diag.map(String)});
  }
  return {graph:"Paley(17)",prime:3,rank:13,parameter_count:17,tangent_codimension:10,free_ternary_digits:7,verified_through_power:precision,firstDiagonal,radical_basis:K.map(v=>v.map(Number)),witnesses};
}
console.log(JSON.stringify(paleyTernaryLift(128),null,2));
