// Independent direct orbit moment and arithmetic-budget replay.
function replayMoment(){
 const assert=(p,m)=>{if(!p)throw Error(m)}, mod=x=>(x%3+3)%3;
 const add=(a,b)=>mod(a%3+b%3)+3*mod((a/3|0)+(b/3|0)),neg=a=>add(a,a), mul=(a,b)=>mod(a%3*(b%3)-(a/3|0)*(b/3|0))+3*mod(a%3*(b/3|0)+(a/3|0)*(b%3)), tr=a=>mod(2*(a%3));
 const pow=(a,n)=>{let b=1;while(n--)b=mul(b,a);return b},P=Array.from({length:4},(_,i)=>Math.min(pow(4,i),neg(pow(4,i)))),chi=P.map(t=>pow(t,4));
 assert(chi.join()==="1,2,1,2","norm classes");
 let matrices=0;
 for(let beta=0;beta<2;beta++)for(let gamma=0;gamma<2;gamma++)for(let t of P)for(let c=0;c<9;c++)for(let d=0;d<3;d++){
   let M=Array.from({length:7},()=>Array(7).fill(0));
   for(let u=0;u<9;u++){
    const h=add(add(c,neg(mul(mul(u,u),pow(t,7)))),mul(beta,mul(pow(u,3),pow(t,6)))),r=mod(d+gamma*tr(mul(u,pow(t,2)))),v=[h%3,h/3|0,r,u%3,u/3|0,t%3,t/3|0];
    for(let i=0;i<7;i++)for(let j=0;j<7;j++)M[i][j]+=v[i]*v[j];
   }
   for(let i=0;i<7;i++)for(let j=0;j<7;j++)assert(mod(M[i][j])===(i===j&&i<2?pow(t,4):0),"moment");
   matrices++;
 }
 const result=[];
 for(let gamma=0;gamma<2;gamma++){
  const patterns=new Set(),profiles=new Set();let assignments=0;let nonempty=new Set();
  const Qid=[],keys=[];
  for(let g=0;g<4;g++)for(let t=0;t<4;t++){
   Qid.push((2*g+t)%4);let u=mul(P[g],P[t]),r=gamma*tr(mul(P[g],pow(P[t],3))),i=P.indexOf(u);if(i<0){i=P.indexOf(neg(u));r=mod(-r)}keys.push(3*i+r);
  }
  const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n};
  for(let Q=0;Q<16;Q++){
   const j=pop(Q);if(j>2)continue;
   let allowed=0;for(let i=0;i<16;i++)if(Q>>Qid[i]&1)allowed|=1<<i;
   for(let mask=allowed;;mask=(mask-1)&allowed){
    const A=pop(mask);
    if(A%3===0){
     let row=[0,0,0,0],col=[0,0,0,0],aq=[0,0,0,0],seen=new Set();
     for(let i=0;i<16;i++)if(mask>>i&1){row[i>>2]++;col[i&3]++;aq[Qid[i]]++;seen.add(keys[i]);}
     if(seen.size===A){
      // Every admissible q weight differs from aq[q] by a multiple of three.
      // Evaluate the entire 2x2 moment tensor using these residues.
      let z=chi.reduce((s,x,i)=>s+x*col[i],0);
      let M=[[z,0],[0,z]];
      for(let i=0;i<4;i++){let v=[P[i]%3,P[i]/3|0];for(let a=0;a<2;a++)for(let b=0;b<2;b++)M[a][b]+=aq[i]*v[a]*v[b]}
      if(M.every(r=>r.every(x=>mod(x)===0))){
       const visit=(q,WJ)=>{if(q<4){if(Q>>q&1){for(let w=aq[q];w<=12;w+=3)visit(q+1,WJ+w)}else visit(q+1,WJ);return}
        if(WJ%3)return;
        if(gamma===0?WJ%9!==6:row.some((r,g)=>mod(WJ/3+1-col[g]-r+((mask>>(5*g))&1))))return;
        for(let WH=0;WH<=27;WH+=9)if(WH>=3*A&&WH>=WJ&&WH-WJ<=12*(4-j)){
         assignments++;patterns.add(Q+","+mask);profiles.add([j,WJ,A,WH].join(","));if(A){nonempty.add(Q+","+mask);assert(aq.filter(x=>x!==0).length===1,"split stable orbits");}
        }
       };visit(0,0);
      }
     }
    }
    if(mask===0)break;
   }
  }
  assert(profiles.size===(gamma?9:18)&&patterns.size===(gamma?10:74)&&assignments===(gamma?120:888)&&nonempty.size===(gamma?0:64),"budget");
  result.push({gamma,profiles:[...profiles].sort(),patterns:patterns.size,assignments,nonempty:nonempty.size});
 }
 return {matrices,result};
}
console.log(JSON.stringify(replayMoment(),null,2));
