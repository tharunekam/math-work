function abs(x){return x<0n?-x:x}
function gcd(a,b){a=abs(a);b=abs(b);while(b){let r=a%b;a=b;b=r}return a}
function frac(a,b=1n){if(!b)throw Error('zero denominator');if(b<0n){a=-a;b=-b}let g=gcd(a,b);return [a/g,b/g]}
function plus(a,b){let g=gcd(a[1],b[1]),d=b[1]/g,q=a[1]/g;return frac(a[0]*d+b[0]*q,a[1]*d)}
function neg(a){return [-a[0],a[1]]}
function minus(a,b){return plus(a,neg(b))}
function mult(a,b){let u=gcd(a[0],b[1]),v=gcd(b[0],a[1]);return [a[0]/u*(b[0]/v),a[1]/v*(b[1]/u)]}
function div(a,b){return mult(a,frac(b[1],b[0]))}
function eq(a,b){return a[0]===b[0]&&a[1]===b[1]}
function int(a){return [BigInt(a),1n]}
function key(a){return a[0]+'/'+a[1]}
function isqrt(n){if(n<0n)throw Error('negative');if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let v=(x+n/x)/2n;if(v>=x)return x;x=v;}}
function enumPencil(marks){
 const xs=marks.map(BigInt),ds=xs.map((x,i)=>xs.reduce((z,y,j)=>i===j?z:z*abs(x-y),1n));
 const lm=ds.reduce((a,b)=>a/gcd(a,b)*b,1n),w=ds.map(d=>lm/d);
 const scale=1n<<150n;function floorsqrt(n,d){return isqrt(n*scale*scale/d)}
 function bound(used){
   if(used.length===1){
   const a=used[0],rr=xs.map(x=>isqrt(1n+a*x));
   if(rr.every((q,i)=>q*q===1n+a*xs[i])){
    let rows=[];for(let n=2n;n<=1073741824n;n*=2n){
     let ok=true,witness=[];for(let mask=0;mask<8;mask++){
      let d0=0n,d1=0n,err=int(0);
      for(let i=0;i<4;i++){const sg=i===0||((mask>>(i-1))&1)?1n:-1n,v=sg*w[i]*rr[i];d0+=v*xs[i];d1+=v;err=plus(err,frac(abs(v),xs[i]));}
      const pass=d0===0n ?4n*n*abs(d1)*err[1]>err[0]:(8n*n*n*abs(d0)-8n*n*abs(d1))*err[1]>err[0];
      if(!pass)ok=false;witness.push([String(d0),String(d1),key(err),pass]);
     }
     if(ok)return {n:Number(n),method:'first-order exact square fiber',checks:witness};
    }
   }
  }
 const k=3-used.length,den0=used.reduce((z,a)=>z*a,1n);let checks=[];
   for(let n=2n;n<=1073741824n;n*=2n){
     const box=xs.map(x=>{const num=used.reduce((z,a)=>z*(a*x+1n),1n),lo=floorsqrt(num*x**BigInt(k),den0),hi=floorsqrt(num*(n*x+1n)**BigInt(k),den0*n**BigInt(k))+1n;return [lo,hi];});
     let surviving=[];let intervals=[];
     for(let mask=0;mask<8;mask++){
        let lo=0n,hi=0n;for(let i=0;i<4;i++){const sign=i===0||((mask>>(i-1))&1)?1:-1,[a,b]=box[i];if(sign===1){lo+=w[i]*a;hi+=w[i]*b;}else{lo-=w[i]*b;hi-=w[i]*a;}}
        if(lo<=0n&&hi>=0n)surviving.push(mask);
        intervals.push([lo.toString(),hi.toString()]);
     }
     if(!surviving.length)return {n:Number(n),intervals,scalebits:150};
     checks.push([String(n),surviving]);
   }
   return {n:null,checks};
 }
 function squareSlope(x){let p=xs.reduce((p,i)=>p*(1n+x*i),1n);return isqrt(p)**2n===p}
 function pm(a,b){let z=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)z[i+j]+=a[i]*b[j];return z;}
 function pa(a,b){return Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n))}
 function ps(a,m){return a.map(z=>z*m)}
 function poly(a,b){
   const f=xs.map((x,i)=>{let v=w[i]**2n*(1n+a*x)*(1n+b*x);return [v,v*x]});
   let t=pa(pa(f[0],f[1]),ps(pa(f[2],f[3]),-1n)),g=pm(f[0],f[1]),j=pm(f[2],f[3]);
   let v=pa(pm(t,t),ps(pa(g,j),-4n)),p=pa(pm(v,v),ps(pm(g,j),-64n));
   while(p.length&&p.at(-1)===0n)p.pop();
   if(!p.length)throw Error('identically zero radical norm');
   let d=p.reduce(gcd,0n);return p.map(x=>x/d);
 }
 const bin=[[1],[1,1],[1,2,1],[1,3,3,1],[1,4,6,4,1]].map(row=>row.map(BigInt)),ev=(p,t)=>p.reduceRight((v,a)=>v*t+a,0n);
 function allRoots(p,minimum){
   if(p.length===1)return [];
   const lc=abs(p.at(-1)),mx=p.slice(0,-1).reduce((a,b)=>a>abs(b)?a:abs(b),0n);
   let ub=2n+mx/lc,lo=minimum,d=p.length-1,out=[];const stack=lo<=ub?[[lo,ub]]:[];
   while(stack.length){const [l,u]=stack.pop();if(l===u){if(ev(p,l)===0n)out.push(l);continue;}
     const s=Array.from({length:d+1},(_,i)=>p.reduce((v,c,j)=>v+(j<i?0n:c*bin[j][i]*l**BigInt(j-i)),0n));
     const yy=s.map((_,k)=>{let v=0n;for(let i=0;i<=k;i++)v+=s[i]*(u-l)**BigInt(i)*bin[d-i][k-i];return v});
     if(yy.every(z=>z>0n)||yy.every(z=>z<0n))continue;let h=(u+l)/2n;stack.push([l,h],[h+1n,u]);
   }
   return out.sort((a,b)=>a<b?-1:1);
 }
 function check(a,b,c){
  const ys=xs.map(x=>(1n+a*x)*(1n+b*x)*(1n+c*x));
  if(ys.some(y=>isqrt(y)**2n!==y))return null;
  const v=ys.map(isqrt),masks=[];
  for(let mask=0;mask<8;mask++){
    let z=0n;for(let i=0;i<4;i++)z+=w[i]*v[i]*(i===0||((mask>>(i-1))&1)?1n:-1n);
    if(z===0n)masks.push(mask);
  }
  return masks.length?{slopes:[a,b,c].map(String),marks,ys:v.map(String),masks}:null;
 }
 const first=bound([]),cs=[],models=[];if(!first.n||first.n>2000000)return {marks,first,partial:'first slope enumeration pending'};
 for(let a=1n;a<BigInt(first.n);a++)if(squareSlope(a)){
    const sec=bound([a]),r={a:String(a),second:sec,b:[]};cs.push(r);
    if(!sec.n||sec.n>2000000){r.partial='second slope enumeration pending';continue;}
    for(let b=a+1n;b<BigInt(sec.n);b++)if(squareSlope(b)){
       const p=poly(a,b),roots=allRoots(p,b+1n);r.b.push({b:String(b),norm:p.map(String),c:roots.map(String)});
       for(const c of roots){let q=check(a,b,c);if(q)models.push(q);}
    }
 }
 return {marks,first,coefficients:cs,models};
}function fourthBound(marks,K){
 const xs=marks.map(BigInt),en=BigInt(K),m=xs.map((x,i)=>xs.reduce((z,y,j)=>z*(j===i?1n:x-y),1n)),M=m.reduce((a,b)=>a/gcd(a,b)*abs(b),1n),W=m.map(d=>M/d),sum=xs.reduce((a,b)=>a+b),scale=1n<<120n,S=M*scale;
 const wg=W,bg=W.map((w,i)=>-w*(sum-xs[i]));
 const stat=Array.from({length:4},()=>({bad:0,upper:0n,maxBox:null})),dens=[en,2n*en,3n*en],de=dens.reduce((a,b)=>a*b);
 function floor(a,b){let z=a/b;return a<0n&&a%b?z-1n:z}
 for(let i=0;i<K;i++)for(let j=0;j<K;j++)for(let k=0;k<K;k++){
  const b=[BigInt(i),BigInt(j),BigInt(k)];
  const yy=xs.map(x=>{let lo=1n,hi=1n;for(let q=0;q<3;q++){lo*=x*dens[q]+b[q];hi*=x*dens[q]+b[q]+1n;}return [isqrt(lo*scale*scale/de),isqrt(hi*scale*scale/de)+1n]});
  for(let mask=0;mask<4;mask++){
   let w=[0n,0n],q=[0n,0n];for(let ix=0;ix<3;ix++){let sign=ix===0?1n:((mask>>(ix-1))&1)?-1n:1n;
    for(let [a,v] of [[w,wg[ix]*sign],[q,bg[ix]*sign]]){
       a[0]+=v*yy[ix][v<0n?1:0];a[1]+=v*yy[ix][v<0n?0:1];}
   }
   if(w[0]<=0n&&w[1]>=0n){stat[mask].bad++;continue;}
   for(const z of w)for(const t of q){let f=floor(S*S-2n*t*z-sum*z*z,z*z);if(f>stat[mask].upper){stat[mask].upper=f;stat[mask].maxBox=[i,j,k];}}
  }
 }
 return {marks,K,cases:stat.map(x=>({...x,upper:String(x.upper)}))};
}function chordPairs(model,cap=2000000){
 const xs=model.marks.map(BigInt),ys=model.ys.map(BigInt),a=model.slopes.map(BigInt),d=xs.map((x,i)=>xs.reduce((z,y,j)=>j===i?z:z*(x-y),1n));
 const A=a.reduce((a,b)=>a+b),B=a[0]*a[1]+a[1]*a[2]+a[0]*a[2],C=a.reduce((x,y)=>x*y),fis=x=>((C*x+B)*x+A)*x+1n;
 const cmp=(a,b)=>a[0]*b[1]-b[0]*a[1],ab=a=>[abs(a[0]),a[1]];
 const out=[];
 for(const mask of model.masks){const sy=ys.map((y,i)=>((i===0||((mask>>(i-1))&1))?1n:-1n)*(d[i]<0n?-1n:1n)*y);
  for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
   const m=frac(sy[i]-sy[j],xs[i]-xs[j]),h=minus(div(minus(mult(m,m),int(B)),int(C)),int(xs[i]+xs[j])),k=plus(int(sy[i]),mult(m,minus(h,int(xs[i])))),fp=plus(int(A),mult(h,plus(int(2n*B),mult(int(3n*C),h))));
   if(!eq(mult(k,k),plus(int(1),mult(h,plus(int(A),mult(h,plus(int(B),mult(int(C),h))))))))throw Error('invalid anchor');
   const k2=mult(k,k);
   function large(t){return cmp(int(t),plus(mult(int(2),ab(h)),int(2)))>=0n&&cmp(int(t*t*C),mult(int(8),ab(fp)))>=0n&&t*C>=B&&cmp(int(t**3n*C),mult(int(1024),k2))>0n}
   let hi=1n;while(hi<BigInt(cap)&&!large(hi))hi*=2n;hi=hi>BigInt(cap)?BigInt(cap):hi;
   let row={input:[String(xs[i]),String(xs[j])],h:key(h),k:key(k),complete:false};out.push(row);if(!large(hi))continue;
   let lo=0n;while(hi-lo>1n){let t=(hi+lo)/2n;if(large(t))hi=t;else lo=t;}
   let pairs=new Set(),inputs=[];
   for(let t=1n;t<hi;t++){
     let val=fis(t),y=isqrt(val);if(y*y!==val)continue;inputs.push(t);
     for(let yy of [y,-y]){
      let mm;if(eq(int(t),h)){if(!eq(int(yy),k)||!k[0])continue;mm=div(fp,mult(int(2),k));}else mm=div(minus(int(yy),k),minus(int(t),h));
      let u=minus(minus(div(minus(mult(mm,mm),int(B)),int(C)),h),int(t));
      if(u[1]!==1n||u[0]<=t)continue;
      let w=plus(k,mult(mm,minus(u,h)));if(w[1]!==1n||w[0]*w[0]!==fis(u[0]))throw Error('false output');
      pairs.add([t,u[0]].join(','));
     }
   }
   row.complete=true;row.smaller_exclusive=String(hi);row.square_inputs=inputs.map(String);row.pairs=[...pairs];
   let other=xs.filter((_,u)=>u!==i&&u!==j).sort((p,q)=>p<q?-1:1);if(!pairs.has(other.join(',')))throw Error('missing known complement');
  }
 }
 return out;
}
function classifyCatalog(data){
 const models=data.models.map(row=>({abc:row.abc.map(String),x:row.x.map(String)}));
 if(models.length!==210 || !models.every(m=>m.x.every(x=>Number.isSafeInteger(Number(x))&&Number(x)>0)))throw Error('source binding');
 const recorded=[[4,8,17,89],[8,17,89,4870844],[1,8,12,25],[4,8,134,506],[4,12,15,259],[2,17,23,24],[20,41,161,6240],[1,2,13,1656],[6,26,70,121]];
 const known=new Set(recorded.map(z=>z.join(','))),nines=recorded.map(enumPencil),pilot=[[1,8,12],[4,8,17],[2,17,23]],prior=new Set(pilot.map(z=>z.join(',')));
 const select=new Map();for(let v of models){const x=v.x.map(Number);for(let i=0;i<x.length;i++)for(let j=i+1;j<x.length;j++)for(let k=j+1;k<x.length;k++){
   let m=[x[i],x[j],x[k]].sort((a,b)=>a-b),id=m.join(',');if(m[2]<=256&&!select.has(id))select.set(id,m);
 }}
 const others=[];for(let [id,m] of select)if(!prior.has(id)){let z=fourthBound(m,4);let upper=Math.max(...z.cases.map(x=>Number(x.upper)));
   if(!z.cases.some(c=>c.bad)&&upper>=1&&upper<=1024)others.push({m,max:upper});
 }
 others.sort((a,b)=>a.max-b.max);
 function run(rows){
   const seen=new Map(),anchors=[],discoveries=[],incomplete=[];
   for(let m of rows){const z=fourthBound(m,4),upper=Math.max(...z.cases.map(c=>Number(c.upper)));if(z.cases.some(c=>c.bad))throw Error('unbounded fourth');
     let tested=0,hits=[];for(let j=1;j<=upper;j++){if(m.includes(j))continue;let v=[...m,j].sort((a,b)=>a-b),id=v.join(',');
       if(!seen.has(id)){const q=enumPencil(v),inconclusive=q.partial||q.coefficients.some(x=>x.partial);
          if(inconclusive)incomplete.push(id);seen.set(id,q.models||[]);if(q.models.length&&!known.has(id))discoveries.push(...q.models);}
       if(seen.get(id).length)hits.push(id);tested++;
     }
     anchors.push({marks:m,fourth_by_sign:z.cases.map(c=>c.upper),upper,tested,hits});
   }
   return {anchors,distinct_quartets:seen.size,incomplete,discoveries,models:[...seen.values()].filter(x=>x.length).flat()};
 }
 const three=run(pilot),full=run(others.map(z=>z.m)),anchors=full.discoveries.map(m=>({model:m,complements:chordPairs(m)}));
 return {source_blob:'61b22d59cf1900572d4f2afa631f3a21b516c45e',nine_signed_quadruples:nines,three_anchor_control:three,eligible_source_triples:select.size,new_anchors:full,complements:anchors};
}
const fs=require('node:fs'),crypto=require('node:crypto');
const bytes=fs.readFileSync(process.argv[2]); const oid=crypto.createHash('sha1').update(Buffer.from('blob '+bytes.length+'\0')).update(bytes).digest('hex');
if(oid!=='61b22d59cf1900572d4f2afa631f3a21b516c45e')throw Error('unexpected catalog blob '+oid);
process.stdout.write(JSON.stringify(classifyCatalog(JSON.parse(bytes.toString('utf8'))))+'\n');
