const positive = x => Math.max(0,x);
export function replay() {
  let prefixTests=0,preisTests=0,debitTests=0;
  for(let n=2;n<=7;n++) for(let k=0;k<12;k++) {
    const w=Array.from({length:n},(_,j)=>1+(13*j+7*k+j*k)%9);
    const B=w.reduce((a,b)=>a+b,0), t=Math.ceil((1+k%4)*B/4);
    for(let mask=0;mask<2**n;mask++) {
      let pos=0,twiceI=0,C=0;
      for(let i=0;i<n;i++) {
        const end=Math.min(t,pos+w[i]);
        if(mask>>i&1) {C+=w[i]; twiceI+=positive(t-pos)**2-positive(t-end)**2;}
        pos+=w[i];
      }
      const U=B-C,r=positive(t-U),d=positive(t-C);
      if(twiceI>t*t-d*d || r+d>t || 2*(r*r+d*d)<positive(2*t-B)**2)throw Error("prefix cap");
      prefixTests++;
      const m=Math.max(...w);
      if(2*m>=B && r*r+d*d<positive(t-m)**2+positive(t-B+m)**2)throw Error("dominant atom");
      preisTests++;
    }
  }
  const t=12;
  for(let p=0;p<=12;p++)for(let m=0;m<=15;m++)for(let L=0;L<=m;L++)for(let s=0;s<=6;s++)for(let a=1;a<=5;a++)for(let c=1;c<=4;c++) {
    const cap=p*s,lhs=a*t*Math.min(m*t,cap)-c*p*m*t;
    const base=cap*positive(a*t-c*p), debit=c*p*positive(L*t-cap)+positive(c*p-a*t)*Math.min(L*t,cap);
    if(lhs>base-debit)throw Error("source debit");debitTests++;
  }
  return {prefixTests,dominantTests:preisTests,debitTests};
}
if(import.meta.url===new URL("file:"+process.argv[1]).href)console.log(JSON.stringify(replay()));
