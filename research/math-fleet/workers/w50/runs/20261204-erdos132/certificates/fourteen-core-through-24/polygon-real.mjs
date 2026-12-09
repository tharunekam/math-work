import {pathToFileURL} from 'node:url';
function realCyclotomic(n) {
  const trim = p => { const v=p.slice(); while(v.length&&v.at(-1)===0)v.pop(); return v; };
  const sum=(a,b,sign=1)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+sign*(b[i]||0)));
  const product=(a,b)=>{if(!a.length||!b.length)return [];const v=Array(a.length+b.length-1).fill(0);
    for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)v[i+j]+=a[i]*b[j];return trim(v);};
  function divmod(a,b){let v=trim(a),u=Array(Math.max(0,v.length-b.length+1)).fill(0);
    if(b.at(-1)!==1)throw Error('expected monic divisor');
    while(v.length>=b.length){const k=v.length-b.length,t=v.at(-1);u[k]=t;for(let i=0;i<b.length;i++)v[k+i]-=t*b[i];v=trim(v);}
    return [trim(u),v];}
  const cyclo=[];
  for(let m=1;m<=2*n;m++){let p=Array(m+1).fill(0);p[0]=-1;p[m]=1;
    for(let d=1;d<m;d++)if(m%d===0){const [q,r]=divmod(p,cyclo[d]);if(r.length)throw Error('cyclotomic factor');p=q;}
    cyclo[m]=p;}
  const raw=cyclo[2*n],dim=(raw.length-1)/2;
  if(!Number.isInteger(dim))throw Error('real field dimension');
  let P=[raw[dim]],prev=[2],cur=[0,1];
  for(let j=1;j<=dim;j++){P=sum(P,cur.map(x=>raw[dim+j]*x));const next=sum(product([0,1],cur),prev,-1);prev=cur;cur=next;}
  const red=p=>{const r=divmod(p,P)[1];if(r.some(x=>!Number.isSafeInteger(x)))throw Error('field overflow');return r;};
  const mul=(a,b)=>red(product(a,b)),add=(a,b)=>red(sum(a,b)),sub=(a,b)=>red(sum(a,b,-1));
  const cos=[[2],[0,1]];
  for(let j=2;j<=2*n;j++)cos.push(sub(mul([0,1],cos[j-1]),cos[j-2]));
  if(cos[2*n].join(',')!=='2')throw Error('root-of-unity period');
  const ct=k=>cos[((k%(2*n))+2*n)%(2*n)];
  // Compute an exact inverse numerator and denominator with rational Gaussian elimination.
  // The integer P represents the real subfield of the primitive 2n-th cyclotomic field.
  const inversion=new Map();
  function inv(a){
    const key=a.join(',');if(inversion.has(key))return inversion.get(key);
    if(!a.length)throw Error('zero divisor');
    const abs=x=>x<0n?-x:x;
    const gcd=(x,y)=>y===0n?abs(x):gcd(y,x%y);
    const frac=(x,y)=>{if(y===0n)throw Error('zero denominator');const g=gcd(x,y)*(y<0n?-1n:1n);return [x/g,y/g];};
    const plus=(u,v,s)=>frac(u[0]*v[1]+s*v[0]*u[1],u[1]*v[1]);
    const times=(u,v)=>frac(u[0]*v[0],u[1]*v[1]);
    const cols=Array.from({length:dim},(_,j)=>mul(a,[...Array(j).fill(0),1]));
    const M=Array.from({length:dim},(_,i)=>[...cols.map(c=>[BigInt(c[i]||0),1n]),[i===0?1n:0n,1n]]);
    for(let j=0;j<dim;j++){let p=j;while(p<dim&&M[p][j][0]===0n)p++;if(p===dim)throw Error('singular cyclotomic element');
      [M[p],M[j]]=[M[j],M[p]];const h=M[j][j];M[j]=M[j].map(e=>times(e,frac(h[1],h[0])));
      for(let t=0;t<dim;t++)if(j!==t){const v=M[t][j];M[t]=M[t].map((w,i)=>plus(w,times(v,M[j][i]),-1n));}
    }
    const vec=M.map(r=>r[dim]);let den=1n;for(const [_,v] of vec)den=den*v/gcd(den,v);
    const p=trim(vec.map(([u,v])=>Number(u*(den/v)))), d=Number(den);
    if(!Number.isSafeInteger(d)||p.some(x=>!Number.isSafeInteger(x))||mul(a,p).join(',')!==String(d))throw Error('invalid exact inverse');
    const res=[p,d];inversion.set(key,res);return res;
  }
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  function rat(p,d){const v=trim(p);let g=Math.abs(d);for(const t of v)g=gcd(t,g);g*=d<0?-1:1;return {p:v.map(t=>t/g),d:d/g};}
  const quotient=(a,b)=>{const [u,d]=inv(b);return rat(mul(a,u),d);};
  return {P,ct,mul,add,sub,quotient,rat};
}
function polygonObservers(n, hasCenter, missing, budget, expectedPalette=7) {
  const {P,ct,mul,add,sub,quotient,rat}=realCyclotomic(n);
  const vertices=Array.from({length:n},(_,j)=>j).filter(j=>j!==missing);
  const one=rat([1],1),zero=rat([],1),ring=vertices.map(j=>({axis:2*j,b:one}));
  const base=hasCenter?[...ring,{axis:0,b:zero}]:ring;
  const key=a=>a.p.join(',')+'/'+a.d;
  const scale=(p,n)=>p.map(x=>x*n);
  function distance(x,y){
    const a=x.b.p,b=y.b.p,u=x.b.d,v=y.b.d;
    const xx=scale(mul(a,a),v*v),yy=scale(mul(b,b),u*u);
    const cross=scale(mul(mul(a,b),ct(x.axis-y.axis)),u*v);
    const numerator=sub(add(xx,yy),cross);
    if(!Number.isSafeInteger(u*u*v*v))throw Error('denominator bound');
    return rat(numerator,u*u*v*v);
  }
  const palette=new Map();
  for(let j=0;j<base.length;j++)for(let i=0;i<j;i++){
    const label=distance(base[i],base[j]);palette.set(key(label),label.p);
    if(label.d!==1)throw Error('nonintegral old chord');
  }
  if(palette.size!==expectedPalette||vertices.length<=palette.size+budget||vertices.length-2*budget<3)throw Error('two old labels not forced');
  const labels=[...palette.values()], options=[];
  let choices=0,firstMatch=0;
  for(let axis=0;axis<n;axis++) {
    // Rotation permutes these directions on the complete ring. Orbit compression
    // is unnecessary at these three small orders.
    const C=[...new Map(vertices.map(j=>{const v=ct(axis-2*j);return [v.join(','),v]})).values()];
    const located=new Set();
    for(let j=0;j<C.length;j++)for(let i=0;i<j;i++)for(const first of labels)for(const second of labels){
      if(first.join(',')===second.join(','))continue;
      choices++;
      const X=sub(first,second),Y=sub(C[j],C[i]);
      const XX=mul(X,X),YY=mul(Y,Y),XY=mul(X,Y);
      if(sub(sub(add(XX,YY),mul(XY,C[i])),mul(first,YY)).length)continue;
      firstMatch++;
      const b=quotient(X,Y),s=key(b);
      if(located.has(s))continue;located.add(s);
      const site={axis,b};
      const values=base.map(q=>distance(q,site));
      if(values.some(v=>!v.p.length))continue;
      const nova=new Set(values.map(key).filter(v=>!palette.has(v)));
      if(nova.size<=budget)options.push(site);
    }
  }
  if(!hasCenter){
    const site={axis:0,b:zero};
    if(new Set(base.map(s=>key(distance(s,site))).filter(x=>!palette.has(x))).size<=budget)options.push(site);
  }
  return {n,hasCenter,missing,budget,P,base,options,choices,firstMatch,palette:[...palette.keys()],distance:(x,y)=>key(distance(x,y))};
}

export {realCyclotomic, polygonObservers};
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
const out={};
for(const [n,c,m] of [[13,true,-1],[14,false,-1],[15,false,0]]) {
  const a=polygonObservers(n,c,m,4);
  out[n]={minimalPolynomial:a.P,assignments:a.choices,firstMatch:a.firstMatch,additionalSites:a.options};
}
console.log(JSON.stringify(out,null,2));
}
