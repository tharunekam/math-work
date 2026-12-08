function audit(n,p) {
  const M=6*n, tau=2*Math.PI/p;
  const center=new Float64Array(p), cosine=new Float64Array(p), sine=new Float64Array(p), V=[];
  for(let b=0;b<2*n;b++) for(let a=0;a<2*n;a++) {
    const x=a+M*b, theta=tau*((M/2*b*b)%p);
    V.push(x); center[x]=1; cosine[x]=Math.cos(theta); sine[x]=Math.sin(theta);
  }
  const maps=[center,...[cosine,sine].flatMap(z=>[1,-1].map(sign=>Float64Array.from(center,(v,i)=>(v+sign*z[i])/2)))];
  const hits=maps.map(()=>[]), all=[];
  let max_formula_error=0,min_signal=1;
  function coefficient(f,h,k) {
    let re=0,im=0;
    for(const x of V) {
      const w=f[x]*f[(x+h)%p]/p, angle=-tau*((k*x)%p);
      re+=w*Math.cos(angle);im+=w*Math.sin(angle);
    }
    return [re,im];
  }
  function add(z,w){return [z[0]+w[0],z[1]+w[1]]}
  function mul(z,w){return [z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]]}
  function phase(t){return [Math.cos(tau*(t%p)),Math.sin(tau*(t%p))]}
  for(let v=n/2;v<n;v++)for(let u=0;u<n;u++) {
    const h=u+M*v,A=2*n-u,B=2*n-v,T=M/2*v*v;
    const direct=add(coefficient(cosine,h,v),coefficient(sine,h,v));
    let lo=[0,0],hi=[0,0];for(let a=0;a<A;a++)lo=add(lo,phase(-v*a));for(let b=0;b<B;b++)hi=add(hi,phase(-2*M*v*b));
    const closed=mul(lo,add(mul([B,0],phase(T)),mul(phase(-T),hi))).map(j=>j/(2*p));
    max_formula_error=Math.max(max_formula_error,Math.hypot(closed[0]-direct[0],closed[1]-direct[1]));
    min_signal=Math.min(min_signal,Math.hypot(...direct));
    const full=maps.map(f=>Math.hypot(...coefficient(f,h,v)));
    for(let c=0;c<maps.length;c++) if(full[c]>=n*n/(80*p))hits[c].push([h,v]);
    all.push(full);
  }
  const pick=hits.reduce((i,z,j)=>z.length>hits[i].length?j:i,0);
  if(min_signal<n*n/(8*p)||hits[pick].length<n*n/10||max_formula_error>1e-12)throw Error('base');
  function pair(f,v) {
    const X=V.filter(x=>f[x]!==0), tr=new Float64Array(p),ti=new Float64Array(p);
    let ar=0,ai=0,mean=0;
    for(const x of X){const [c,d]=phase(-v*x);ar+=f[x]*c/p;ai+=f[x]*d/p;mean+=f[x]/p;
      for(const y of X){const t=(y-x+p)%p,z=f[x]*f[y]/p;tr[t]+=z*c;ti[t]+=z*d;}}
    let r=0,i=0,good=[];const eta=Math.hypot(ar,ai),limit=eta*eta/2;
    for(let t=0;t<p;t++){r+=tr[t]/p;i+=ti[t]/p;if(Math.hypot(tr[t],ti[t])>=limit)good.push(t);}
    const err=Math.hypot(r-mean*ar,i-mean*ai);
    if(err>1e-12||good.length<p*limit)throw Error('extension');
    return {support:X.length,input_amplitude:eta,threshold:limit,heavy_extensions:good.length,mean_error:err,t:good[Math.floor(good.length/3)]};
  }
  const extensions=[];
  for(const j of [0,Math.floor(hits[pick].length/2),hits[pick].length-1]){
    const [h,k]=hits[pick][j],f=maps[pick],g=Float64Array.from(f,(z,x)=>z*f[(x+h)%p]);
    const step=pair(g,k),gg=Float64Array.from(g,(z,x)=>z*g[(x+step.t)%p]);extensions.push({h,k,second:step,third:pair(gg,k)});
  }
  return {n,p,first_increments:n*n/2,formula_error:max_formula_error,min_combined_signal:min_signal,proven_floor:n*n/(8*p),first_heavy_by_input:hits.map(z=>z.length),input:pick,extensions};
}
const report=[[8,2309],[12,5189],[16,9221],[24,20743]].map(([n,p])=>audit(n,p));
console.log(JSON.stringify(report,null,2));
