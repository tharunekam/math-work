// Exact finite corroboration.
function(){
 const mod=n=>((n%3)+3)%3,P=Array.from({length:9},(_,i)=>[i%3,Math.floor(i/3)]),assert=x=>{if(!x)throw Error("check failed")};
 let checked=0,valid=0,triples=0,rank2=0,oppositeMatchChecks=0,rank2MaxMatch=0,splitMax=0;
 for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++){
  const Q=(x,y)=>mod(a*x*x+b*x*y+c*y*y),norm=(p,q)=>Q(p[0]-q[0],p[1]-q[1]);
  const nondeg=mod(4*a*c-b*b)!==0,isotropic=P.slice(1).some(([x,y])=>Q(x,y)===0);
  if(!nondeg)continue;
  for(let mask=1;mask<512;mask++){
   let A=P.filter((_,j)=>mask&(1<<j)),pair=0,unit=true,nonzero=true;
   for(let i=0;i<A.length;i++)for(let j=0;j<i;j++){let d=norm(A[i],A[j]);pair+=d!==0;unit&&=d!==2;nonzero&&=d!==0;}
   if(isotropic&&nonzero){assert(A.length<=3);oppositeMatchChecks++;splitMax=Math.max(splitMax,A.length);}
   checked++;if(!unit||!pair)continue;valid++;
   let spanning=false,three=false;
   for(let i=0;i<A.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
    let x=A[i],y=A[j],z=A[k];
    if(mod((x[0]-z[0])*(y[1]-z[1])-(x[1]-z[1])*(y[0]-z[0]))!==0)spanning=true;
    if(norm(x,y)===1&&norm(x,z)===1&&norm(y,z)===1)three=true;
   }
   if(three){triples++;assert(A.length===3&&!spanning)}
   if(spanning){rank2++;assert(!three);rank2MaxMatch=Math.max(rank2MaxMatch,2)}
  }
 }
 let lineChecks=0;
 for(const [degree,poly] of [[1,[1]],[2,[1,0]],[3,[2,2,0]],[4,[2,1,0,0]]]){
  let q=3**degree,d=Array.from({length:q},(_,n)=>Array.from({length:degree},(_,i)=>Math.floor(n/3**i)%3));let enc=a=>a.reduce((s,v,i)=>s+mod(v)*3**i,0),add=(a,b)=>enc(d[a].map((v,i)=>v+d[b][i])),neg=a=>enc(d[a].map(v=>-v));
  let mul=(a,b)=>{let v=Array(2*degree-1).fill(0);for(let i=0;i<degree;i++)for(let j=0;j<degree;j++)v[i+j]+=d[a][i]*d[b][j];for(let k=v.length-1;k>=degree;k--)for(let j=0;j<degree;j++)v[k-degree+j]-=v[k]*poly[j];return enc(v.slice(0,degree))};
  for(let x=0;x<q;x++)for(let y=0;y<q;y++){let ds=[mul(x,y),mul(add(x,2),add(y,2)),mul(add(x,1),add(y,1))];if(ds.every(v=>v===0||v===1))assert(x===y&&[0,1,2].includes(x));if(ds[0]===1&&ds[1]===1)assert(x===2&&y===2);lineChecks++;}
 }
 return {scope:"exact finite corroboration; ordinary proof is field-independent, Lean candidate ungraded",nondegenerate_F3_supports:checked,unit_palette_valid:valid,unit_triple_supports:triples,spanning_rank2_supports:rank2,rank2_matching_bound:rank2MaxMatch,split_opposite_nonzero_supports:oppositeMatchChecks,split_opposite_maximum:splitMax,field_line_checks:lineChecks,failures:0};
}
console.log(JSON.stringify(replay(),null,2));
