function commonAudit(limit) {
  const P=1260,last=Math.floor((limit-1)/P),bad=new Uint8Array(last+1);
  bad[0]=1;
  const base=[];
  for(let q=2;q*q<=limit;q++){
    let isPrime=true;
    for(const d of base){if(d*d>q)break;if(q%d===0){isPrime=false;break;}}
    if(!isPrime)continue;
    base.push(q);
    if(P%q===0)continue;
    let rem=q%P;
    let m=1;while(rem*m%P!==1)m++;
    if(m<q)m+=Math.ceil((q-m)/P)*P;
    for(let k=(q*m-1)/P;k<=last;k+=q)bad[k]=1;
  }
  const H=[{},{},{}],max=[null,null,null],hard=[];
  let count=0,steps=0;
  function state(x,f){
    let acc=[1],seen=new Uint8Array(f);seen[1]=1;
    function factor(q){
      let exp=0;
      do{x/=q;exp++;}while(x%q===0);
      let power=1;const old=acc.slice();
      for(let k=1;k<=2*exp;k++){
        power=power*(q%f)%f;
        for(const a of old){
          const w=a*power%f;
          if(!seen[w]){seen[w]=1;acc.push(w);}
        }
      }
    }
    for(const q of base){if(q*q>x)break;if(x%q===0)factor(q);}
    if(x>1)factor(x);
    return seen;
  }
  for(let k=1;k<=last;k++)if(!bad[k]){
    const n=P*k+1;count++;
    const first=[0,0];let common;
    for(let f=4;f<=500;f+=5){
      const x=(n+f)/5;
      const w=state(x,f);steps++;
      const a=!!w[(f-x%f)%f];
      let b=false;for(let d=0;d<f;d++)if(w[d]&&(1+5*d)%f===0){b=true;break;}
      if(!first[0]&&a)first[0]=f;if(!first[1]&&b)first[1]=f;
      if(a&&b){common=f;break;}
    }
    if(!common)throw Error("common offset cap at "+n);
    const three=[...first,common];
    for(let i=0;i<3;i++){
      const f=three[i];H[i][f]=(H[i][f]||0)+1;if(!max[i]||f>max[i][1])max[i]=[n,f];
    }
    if(common>59)hard.push([n,...three]);
  }
  return {limit,modulus:P,primeCount:count,offsetsTested:steps,
    independentFirstSecondAndCommonHistograms:H,firstAttainingMaximum:max,commonAbove59:hard};
}
console.log(JSON.stringify(commonAudit(Number(process.argv[2]||10000000000)),null,2));
