function replay() {
  const range=n=>Array.from({length:n},(_,i)=>i);
  const subsets=(a,k)=>k===0?[[]]:a.flatMap((v,i)=>subsets(a.slice(i+1),k-1).map(z=>[v,...z]));
  function slot(h,i,j,aligned){
    if(!aligned)return (j-i+h)%h-1;
    if(h%2===0){const m=h-1;return (i===m?2*j:j===m?2*i:i+j)%m;}
    const s=(i+j)%h;return (s===0?(2*i)%h:s)-1;
  }
  let cases=0,pairs=0,physicalCompanionChecks=0,example=[];
  for(let h=2;h<=8;h++) for(let L=2;L<=5;L++)for(let a=2;a<=Math.min(3,L);a++)
  for(let H=1;H<=2;H++)for(let extra=0;extra<=1;extra++)for(const aligned of [false,true]){
    const slots=range(h-1),labels=range(L),q=(h-1)*L+extra,c=h-1;
    const n=q*H+c+1,r=2*a+1,k=q+a+1;
    if(r>=k)continue;
    for(const i of range(h)){
      const row=range(h).filter(j=>j!==i).map(j=>slot(h,i,j,aligned));
      if(new Set(row).size!==h-1||row.some(s=>s<0||s>=h-1))throw Error("not row bijection");
    }
    const choices=subsets(labels,a),C=choices.length,D=subsets(labels.slice(1),a-1).length;
    const outside=range(q).flatMap(s=>Array(H).fill(s));
    if(outside.length!==n-h)throw Error("outside length");
    let total=0,match=0;
    for(let i=0;i<h;i++)for(let j=i+1;j<h;j++){
      const si=slot(h,i,j,aligned),sj=slot(h,j,i,aligned);
      if(si===sj)match++;
      let actual=0;
      for(const A of choices)for(const B of choices)for(let x=0;x<n;x++)if(x!==i&&x!==j)for(const l of labels){
        const ti=x<h?slot(h,i,x,aligned)*L+l:outside[x-h];
        const tj=x<h?slot(h,j,x,aligned)*L+l:outside[x-h];
        physicalCompanionChecks++;
        if(!B.some(b=>si*L+b===ti)&&!A.some(b=>sj*L+b===tj))actual++;
      }
      const predicted=C*C*L*(n-2)-2*L*L*H*C*D+(si===sj?L*L*H*D*D:0);
      if(predicted!==actual)throw Error(JSON.stringify({h,L,a,H,extra,i,j,actual,predicted}));
      total+=actual;pairs++;
    }
    if(aligned&&match!==(h-1)*Math.floor(h/2))throw Error("alignment optimum");
    if(h===3&&L===3&&a===2&&H===1&&extra===0)example.push({aligned,match,total,n,k,r,physicalFibre:L});
    cases++;
  }
  if(example.length!==2||example[0].total!==243||example[1].total!==315)throw Error(JSON.stringify(example));
  return {status:"passed",scope:"finite exact labelled counting only; no Lean kernel execution",cases,pairs,physicalCompanionChecks,example};
}
console.log(JSON.stringify(replay(), null, 2));
