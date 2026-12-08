// Reproducible exact finite arithmetic; run with node.
function replay(){
 const results=[];
 for(const [degree,mod] of [[2,[1,0]],[3,[2,2,0]],[4,[2,1,0,0]]]){
  const q=3**degree, digits=Array.from({length:q},(_,n)=>Array.from({length:degree},(_,i)=>Math.floor(n/3**i)%3));
  const encode=d=>d.reduce((s,v,i)=>s+((v%3+3)%3)*3**i,0);
  const A=(x,y)=>encode(digits[x].map((v,i)=>v+digits[y][i]));
  const N=x=>encode(digits[x].map(v=>-v));
  const S=(x,y)=>A(x,N(y));
  const M=(x,y)=>{let v=Array(2*degree-1).fill(0);for(let i=0;i<degree;i++)for(let j=0;j<degree;j++)v[i+j]+=digits[x][i]*digits[y][j];for(let k=v.length-1;k>=degree;k--)for(let j=0;j<degree;j++)v[k-degree+j]-=v[k]*mod[j];return encode(v.slice(0,degree));};
  const assert=(x)=>{if(!x)throw Error("failed identity")};
  const inv=Array(q).fill(0);
  for(let x=1;x<q;x++){let row=Array.from({length:q},(_,y)=>M(x,y));assert(new Set(row).size===q);inv[x]=row.indexOf(1)}
  const div=(x,y)=>M(x,inv[y]), sq=x=>M(x,x);
  const chord=(x,y)=>M(S(x,y),S(inv[x],inv[y]));
  let antipodes=0, repeated=0, cross=0, traces=0, cycles=0,twoCycles=0;
  for(let x=1;x<q;x++){
   if(chord(x,1)===1){assert(x===2);antipodes++}
   for(let y=1;y<q;y++)if(x!==y&&chord(x,1)===chord(y,1)){
    let b=chord(x,1);assert(chord(x,y)===M(b,S(1,b)));repeated++;
   }
   const b=chord(x,1), c=S(1,b);
   if(b!==0&&b!==1&&c!==0&&b!==c){
    for(let y of [inv[x],N(inv[x])]){
     assert(![1,b,c].includes(chord(x,y)));cross++;
    }
    for(let i of [1,b,c])for(let j of [1,b,c])for(let k of [1,b,c])if(A(A(i,j),k)===2){
     assert(new Set([i,j,k]).size===3);traces++;
    }
   }
  }
  for(let r=1;r<q;r++)for(let s=1;s<q;s++)if(r!==1&&s!==1&&r!==s){
    cycles++;
    assert(!(S(r,s)===sq(r)&&M(r,S(s,1))===sq(s)&&M(s,S(1,r))===1));
    if(S(r,s)===sq(r)&&M(r,S(1,s))===1){assert(s===A(1,r)&&A(1,sq(r))===0);twoCycles++}
  }
  results.push({q,antipodes,repeated_chord_checks:repeated,cross_chord_checks:cross,triangle_trace_checks:traces,distinct_three_cycle_checks:cycles,two_cycle_solutions:twoCycles});
 }
 return {scope:"exact finite identity corroboration, not a Lean verdict or full field enumeration",results};
}
console.log(JSON.stringify(replay(), null, 2));
