function periods() {
  const gcd=(a,b)=>{a=Math.abs(a);while(b){[a,b]=[b,a%b];}return a;};
  const rows=[];
  let D=1;
  for(let k=0;k<=10;k++) {
    if(k>=2&&Array.from({length:k-2},(_,j)=>j+2).every(q=>k%q!==0))D*=k;
    let pairs=0,candidates=0,furthest=0,negative=0;
    for(let n=1;n<=250;n++){
      let rem=n,w=0;
      for(let q=2;q<=rem;q++)if(rem%q===0){w++;while(rem%q===0)rem/=q;}
      if(w>k)continue;
      for(let a=-2*n;a<=2*n;a++) {
        pairs++;if(a<0)negative++;
        const t=((1-a)%D+D)%D;
        let found=false;
        for(let j=0;j<=k;j++){
          const i=t+j*D;candidates++;
          if(i<0||i>=(k+1)*D)throw Error('index outside interval');
          if(gcd(a+i,n)===1){furthest=Math.max(furthest,i);found=true;break;}
        }
        if(!found)throw Error('factorial interval missed');
      }
    }
    rows.push({k,bound:(k+1)*D,signed_origins:pairs,negative_origins:negative,candidates,furthest});
  }
  return rows;
}

console.log(JSON.stringify(periods(),null,2));
