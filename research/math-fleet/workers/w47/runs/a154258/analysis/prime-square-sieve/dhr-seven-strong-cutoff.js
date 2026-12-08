// Exact integer outward-rounding certificate for the dimension-2 DHR integral.
// Assumes the published brackets 5.35<alpha_2<5.36, 4.26<beta_2<4.27,
// 25.37<8 exp(2 gamma)<25.39, and the standard monotonicity of F_2,f_2.
// No floating point arithmetic enters the certificate.
const S=10n**12n, K=100n, N=1000;
const floor=(a,b)=>{if(a<0n||b<=0n)throw Error("bad floor");return a/b};
const ceil=(a,b)=>(a+b-1n)/b;
const sq=x=>BigInt(x)**2n;
const max=(a,b)=>a>b?a:b, min=(a,b)=>a<b?a:b;
let hl=[0n],hu=[0n], fl=[0n],fu=[0n], ll=[0n],lu=[0n];
let rlo=S,rhi=S;
for(let n=1;n<=N;n++){
  const a=sq(n-1),b=sq(n),delta=b-a;
  if(n<=535){
    if(n>200){
      rlo-=ceil(hu[n-200]*K*K*delta,a*b);
      rhi-=floor(hl[n-201]*K*K*delta,a*b);
    }
    hl[n]=floor(rlo*b,K*K); hu[n]=ceil(rhi*b,K*K);
    if(hl[n]<=0n)throw Error("nonpositive sigma");
    fl[n]=floor(2537n*S*S,100n*hu[n]);
    fu[n]=ceil(2539n*S*S,100n*hl[n]);
  }else if(n===536){
    // s^2 F(s) is increasing across alpha, and F itself is decreasing.
    fl[n]=floor(fl[n-1]*a,b);fu[n]=fu[n-1];
  }else{
    fl[n]=floor(a*fl[n-1]+delta*ll[n-101],b);
    fu[n]=ceil(a*fu[n-1]+delta*lu[n-100],b);
  }
  fl[n]=max(S,fl[n]);fu[n]=min(fu[n],n>1?fu[n-1]:fu[n]);
  if(n<=426){ll[n]=0n;lu[n]=0n}
  else{
    ll[n]=n<=427?0n:floor(a*ll[n-1]+delta*fl[n-100],b);
    lu[n]=ceil(a*lu[n-1]+delta*fu[n-101],b);
    ll[n]=max(ll[n],ll[n-1]);lu[n]=min(S,lu[n]);
  }
  if(fl[n]>fu[n]||ll[n]>lu[n])throw Error("inverted enclosure at "+n);
}
// U=23/20,V=10, mu0=401/100,tau=1/2.
// Substitution t=V(1-1/s) in the rescaled Richert integral.
// Integrand F(t)*(1-U+Ut/V)/(V-t) is bounded by the product
// of F(left) and the increasing nonnegative rational factor at right.
// Enlarge the initial partial interval to a full grid interval.
let I=0n;
for(let n=131;n<=900;n++){
  I+=ceil(fu[n-1]*BigInt(23*n-3000),20000n*BigInt(1000-n));
}
const thresh=36115n*S/10000n+ceil(2n*I*S,ll[1000]);
if(thresh>=7n*S)throw Error("P7 threshold not certified");
const receipt={grid:100,scale:S.toString(),U:"23/20",V:"10",u:"23/10",v:"20",mu0:"401/100",tau:"1/2",F_5_bounds:[fl[500],fu[500]].map(String),f_10_bounds:[ll[1000],lu[1000]].map(String),integral_upper:I.toString(),threshold_upper:thresh.toString(),cutoff_exponent_before_log_loss:"1/20",strictly_below_7:true};
console.log(JSON.stringify(receipt,null,2));

// Stronger cutoff: U=63/50, V=29/4, so u=63/25, v=29/2.
// Use grid coordinates Vgrid=725 and U numerator 126/100.
const vg=725n,un=126n;
const start=Number(vg*(un-100n)/un), end=Number(vg-100n);
let J=0n;
for(let n=start+1;n<=end;n++){
  const t=BigInt(n), num=(100n-un)*vg+un*t;
  J+=ceil(fu[n-1]*num,100n*vg*(vg-t));
}
const bound=(401n*un-10000n)*S/10000n+ceil(2n*J*S,ll[Number(vg)]);
if(bound>=7n*S)throw Error("strong cutoff not certified");
console.log(JSON.stringify({U:"63/50",V:"29/4",u:"63/25",v:"29/2",scale:S.toString(),f_V_lower:ll[Number(vg)].toString(),integral_upper:J.toString(),threshold_upper:bound.toString(),cutoff_exponent_before_log_loss:"2/29",strict_cutoff:"1/15",strictly_below_7:true},null,2));
