function run() {
  const p=65537, B=211, side=22, mod=(n,q=p)=>(n%q+q)%q;
  const ctr=(n,q=p)=>{let u=mod(n,q);return 2*u>q?u-q:u;};
  const A=[], digits=new Map();for(let j=0;j<side;j++)for(let i=0;i<side;i++){const x=i+B*j;A.push(x);digits.set(x,[i,j]);}
  const val=(x,z)=>{const [i,j]=digits.get(x),[k,l]=digits.get(z);return mod(2*i*k+i*l+j*k+3*j*l+2*i+5*j+7*l);};
  const a=10+7*B, ax=digits.get(a), label=x=>{const [i,j]=digits.get(x);return mod(14+i-ax[0]+2*(j-ax[1]));};
  const coefs=new Set(A.map(label));const fhat=k=>{let r=0,i=0;for(const z of A){const u=2*Math.PI*k*z/p;r+=Math.cos(u);i+=Math.sin(u);}return Math.hypot(r,i)/A.length};
  const amplitudes=[...new Set([1,311,...coefs])].map(fhat),minAmplitude=Math.min(...amplitudes);
  if(minAmplitude<1e-6)throw Error('raw label lost');
  let bohrCount=0,maxLow=0,maxHigh=0;for(let d=0;d<p;d++){if(6*Math.abs(ctr(d))>p||6*Math.abs(ctr(311*d))>p)continue;
    const t=ctr(d),i=ctr(t,B),j=(t-i)/B;
    bohrCount++;maxLow=Math.max(maxLow,Math.abs(i));maxHigh=Math.max(maxHigh,Math.abs(j));}
  if(3*maxLow>=B)throw Error('local digit additivity loses a carry');
  function part(start,len,width) {const out=[];let n=len,at=start;while(n>=2*width){out.push([at,width]);at+=width;n-=width;}if(n)out.push([at,n]);return out;}
  function indexParts(N,width){const out=new Array(N);for(const [s,l] of part(0,N,width))for(let i=0;i<l;i++)out[s+i]=[s,l];return out;}
  const coarse=indexParts(p,48);
  const pre=x=>{const [c,W]=coarse[x],res=mod(x-c,2),t=(x-c-res)/2,n=Math.ceil((W-res)/2),[u,l]=indexParts(n,12)[t];return {c,base:c+res+2*u,t:t-u,l};};
  function leaf(t,s){const res=mod(t.t,s),j=(t.t-res)/s,n=Math.ceil((t.l-res)/s),[u,l]=indexParts(n,3)[j];return {a:t.base+2*(res+s*u),j:j-u,l,step:2*s};}
  const pc=new Map(A.map(x=>[x,pre(x)])),cells=new Map();let original=0,stepCerts=0,variableLabelPairs=0;
  for(const x of A){const px=pc.get(x),s=1+mod(px.base,2),X=leaf(px,s);
    for(let n=-6;n<=6;n++)for(const f of [1,311,label(x)]){if(6*Math.abs(ctr(n*X.step*f))>p)throw Error('short step outside the certified Bohr set');stepCerts++;}
    for(const y of A)if(x!==y&&pc.get(y).c===px.c){if(mod(label(x)-label(y))!==mod(x-y))throw Error('local label slope');variableLabelPairs++;}
    for(const z of A){const [i,j]=digits.get(x),[k,l]=digits.get(z);if(mod(i*i+k+3*j+l,7)===0)continue;original++;
      const Z=leaf(pc.get(z),s),key=[X.a,Z.a,s].join(',');if(!cells.has(key))cells.set(key,{X,Z,points:[]});
      cells.get(key).points.push([x,z]);}}
  let denseCells=0,markedReconstructions=0,distinctAnchorPairs=0,localPolynomialChecks=0,totalSelected=0;
  for(const {X,Z,points} of cells.values()){if(points.length<Math.ceil(X.l*Z.l/4))continue;denseCells++;
    const U=new Map();for(const [x,z] of points){if(!U.has(x))U.set(x,[]);U.get(x).push(z);}
    const zz=[...new Set(points.map(v=>v[1]))];let best=[],bz=null;
    for(const z1 of zz)for(const z2 of zz){if(z1===z2)continue;distinctAnchorPairs++;
      const pts=points.filter(([x,z])=>U.get(x).includes(z1)&&U.get(x).includes(z2));
      if(pts.length>best.length){best=pts;bz=[z1,z2];}}
    if(!bz)continue;const [z1,z2]=bz;totalSelected+=best.length;
    for(const [x,z] of best){const g=val(a,z),u=mod(val(x,z1)-val(a,z1)),v=mod(val(x,z2)-val(a,z2));
      if(mod((z2-z1)*(val(x,z)-g)-(z2-z)*u-(z-z1)*v)!==0)throw Error('original anchor identity');
      markedReconstructions++;}
    const [x0,z0]=best[0],[i0,j0]=digits.get(x0),[k0,l0]=digits.get(z0);
    const sx=2*k0+l0+2,sz=2*i0+j0;
    for(const [x,z] of best){if(digits.get(x)[1]!==j0||digits.get(z)[1]!==l0)throw Error('crossed a digit boundary');
      const Xj=(x-x0)/X.step,Zj=(z-z0)/Z.step;
      if(mod(val(x0,z0)+sx*X.step*Xj+sz*Z.step*Zj+2*X.step*Z.step*Xj*Zj-val(x,z)))throw Error('one local biaffine polynomial failed');
      localPolynomialChecks++;}}
  if(!distinctAnchorPairs||!localPolynomialChecks||!variableLabelPairs)throw Error('empty edge replay');
  return {prime:p,digits:side,actualPointDomain:A.length**2,originalMarked:original,distinctGenuineRawLabels:coefs.size,
    smallestNumericalRelativeRawAmplitude:minAmplitude,bohrCount,maxLow,maxHigh,stepCerts,variableLabelPairs,cells:cells.size,
    denseCells,distinctAnchorPairs,markedReconstructions,totalSelected,localPolynomialChecks,nonGlobalLabelWitness:[label(a),label(a+1),label(a+B)]};
}
console.log(JSON.stringify(run(),null,2));
