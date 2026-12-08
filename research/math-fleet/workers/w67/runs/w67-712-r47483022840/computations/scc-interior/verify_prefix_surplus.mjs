const pos=x=>Math.max(0,x);
export function replay(){
  let prefixRows=0,aggregateChecks=0,pricedChecks=0;
  for(const [na,nb] of [[2,2],[2,3],[3,3],[2,4]])for(let seed=0;seed<3;seed++){
    const p=Array.from({
      length:na
    },(_,i)=>2+(i+seed)%4),q=Array.from({
      length:nb
    },(_,j)=>1+(3*j+seed)%5),A=p.reduce((u,v)=>u+v,0),B=q.reduce((u,v)=>u+v,0),t=Math.min(A,B,3+seed);
    for(let mask=0;mask<2**(na*nb);mask++){
      const V=Array(nb).fill(0),rows=[];
      let Z=0;
      for(let i=0;i<na;i++){
        let csum=0,twiceI=0,J=0,s=0,x=0,U=0;
        for(let j=0;j<nb;j++){
          const end=Math.min(t,x+q[j]),l=Math.max(0,end-x);
          if(mask>>(i*nb+j)&1){
            U+=q[j];
            J+=csum*q[j];
          }
          else{
            V[j]+=p[i];
            csum+=q[j];
            s+=l;
            twiceI+=pos(t-x)**2-pos(t-end)**2;
          }
          x+=q[j];
        }
        const r=pos(t-U),h=Math.min(t,B-t,U,B-U),C=Math.max(t,U);
        if(C*(r*r-twiceI-(s-r)**2)+2*t*J<0||s-r<0||s-r>h)throw Error("row");
        rows.push([s-r,h]);
        Z+=p[i]*r;
        prefixRows++;
      }
      for(let j=0;j<nb;j++)Z+=q[j]*pos(t-V[j]);
      for(let m=0;m<2**na;m++)for(let k=0;k<=4;k++){
        let left=0,right=2*k*(t*t-Z)-A*k*k;
        for(let i=0;i<na;i++){
          if(m>>i&1)left+=p[i]*rows[i][0]**2;
          else right-=p[i]*(2*k*rows[i][1]-k*k);
        }
        if(left<right)throw Error("retained set");
        aggregateChecks++;
      }
    }
  }
  for(let h=0;h<=12;h++)for(let lambda=0;lambda<=12;lambda++)for(let a=1;a<=5;a++)for(let cp=0;cp<=10;cp++)for(let m=0;m<=30;m++)for(let t=0;t<=8;t++){
    const inc=pos(2*lambda*h-lambda**2);
    if(a*Math.min(m,t+inc)-cp*m>(t+inc)*pos(a-cp))throw Error("price");
    pricedChecks++;
  }
  return {
    prefixRows,aggregateChecks,pricedChecks
  };
}
if(import.meta.url===new URL("file:"+process.argv[1]).href)console.log(JSON.stringify(replay()));
