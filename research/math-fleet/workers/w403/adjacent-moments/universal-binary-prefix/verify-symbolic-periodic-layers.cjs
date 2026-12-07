'use strict';
const abs=n=>n<0n?-n:n;
function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b];}return a;}
function q(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error('zero denominator');if(d<0n){n=-n;d=-d;}let g=gcd(n,d);return {n:n/g,d:d/g};}
const z=q(0),one=q(1),add=(a,b)=>q(a.n*b.d+b.n*a.d,a.d*b.d),neg=a=>q(-a.n,a.d),mul=(a,b)=>q(a.n*b.n,a.d*b.d);
const pow2=e=>e>=0?q(1n<<BigInt(e)):q(1n,1n<<BigInt(-e));
function trim(a){while(a.length&&a.at(-1).n===0n)a.pop();return a;}
function pAdd(a,b){return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]||z,b[i]||z)));}
const pmulq=(a,v)=>trim(a.map(t=>mul(t,v))),pneg=a=>pmulq(a,q(-1));
function pMul(a,b){let o=[];for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++){while(o.length<=i+j)o.push(z);o[i+j]=add(o[i+j],mul(a[i],b[j]));}return trim(o);}
function shift(a,k){if(k<0){if(a.slice(0,-k).some(v=>v.n!==0n))throw Error('surviving negative slope');return a.slice(-k);}return a.length?Array(k).fill(z).concat(a):[];}
function pEval(a,Z){let y=z;for(let i=a.length-1;i>=0;i--)y=add(mul(y,q(Z)),a[i]);return y;}
function ord2(a){if(a===0n)return 0;let t=0;while(!(a&1n)){a>>=1n;t++;}return t;}
function residue(a,m){a%=m;return a<0n?a+m:a;}
const cache=new Map();
function pattern(c){
 let key=c.n+'/'+c.d;if(cache.has(key))return cache.get(key);if(!(c.d&1n))throw Error('nonintegral bit stream');
 const ds=[],states=[],seen=new Map();let n=c.n;
 while(!seen.has(n)){if(ds.length>60000)throw Error('demonstration cycle budget');seen.set(n,ds.length);states.push(n);const bit=Number(n&1n);ds.push(bit);n=(n-BigInt(bit)*c.d)/2n;}
 const u=seen.get(n),v=ds.length-u,ret={ds,states,u,v,d:c.d,powers:new Map()};cache.set(key,ret);return ret;
}
function powerSum(pt,j){
 if(pt.powers.has(j))return pt.powers.get(j);
 let initial=0n,cycle=0n;for(let i=0;i<pt.u;i++)if(pt.ds[i])initial+=1n<<BigInt(j*i);
 for(let i=0;i<pt.v;i++)if(pt.ds[i+pt.u])cycle+=1n<<BigInt(j*i);
 const res=add(q(initial),q((1n<<BigInt(j*pt.u))*cycle,1n-(1n<<BigInt(j*pt.v))));pt.powers.set(j,res);return res;
}
function prefBits(pt,L){let v=0n;for(let i=0;i<L;i++){let off=i<pt.u?i:pt.u+(i-pt.u)%pt.v;if(pt.ds[off])v+=1n<<BigInt(i);}return v;}
function weightedBits(v,j){let bits=0n;for(let i=0;v;i++,v>>=1n)if(v&1n)bits+=1n<<BigInt(i*j);return bits;}
function takeWord(poly,d,b,J,phase){
 let H=Math.max(0,-b,...poly.map(t=>t.n?Math.max(0,ord2(t.d)-ord2(t.n)):0));
 let a=pmulq(poly,pow2(H)),carry=z,out=Array.from({length:J+1},()=>[]),desc=[];
 for(let i=0;i<=d;i++){
  let c=add(a[i]||z,carry),pt=pattern(c);
  if(i===d){
   const u=prefBits(pt,b+H);for(let j=1;j<=J;j++)out[j]=pAdd(out[j],shift([q(weightedBits(u,j))],i*j));
   desc.push({slope:i,offset:-H,fixed:b+H,pt});break;
  }
  const cur=pt.u+Number(residue(phase.target-BigInt(pt.u),BigInt(pt.v)));carry=q(pt.states[cur],pt.d);
  phase.period=phase.period/gcd(phase.period,BigInt(pt.v))*BigInt(pt.v);phase.threshold=Math.max(phase.threshold,pt.u,1);
  const end=pattern(carry);
  for(let j=1;j<=J;j++){out[j]=pAdd(out[j],shift([powerSum(pt,j)],i*j));out[j]=pAdd(out[j],shift([neg(powerSum(end,j))],(i+1)*j));}
  desc.push({slope:i,offset:-H,fixed:null,pt});
 }
 for(let j=1;j<=J;j++)out[j]=pmulq(out[j],pow2(-j*H));
 return {out,desc};
}
function elementary(pows,J){
 const es=[[one]];for(let k=1;k<=J;k++){let v=[];for(let i=1;i<=k;i++)v=pAdd(v,pmulq(pMul(es[k-i],pows[i]),q(i%2?1:-1)));es[k]=pmulq(v,q(1,k));}return es;
}
function momentE(es,d,J){let v=[one],f=1n;for(let i=1;i<=J;i++){f*=BigInt(d+i-1);v=pAdd(v,pmulq(es[i],q(f)));}return v;}
function statsPattern(pt,len){
 let a=0n,b=0n,S=0n;const pre=BigInt(pt.u),cycle=BigInt(pt.v);
 for(let i=0;i<pt.u&&BigInt(i)<len;i++)if(pt.ds[i]){a++;S+=BigInt(i);}
 if(len<=pre)return[a,S];const m=(len-pre)/cycle,rem=(len-pre)%cycle;
 for(let i=0;i<pt.v;i++)if(pt.ds[pt.u+i]){const start=BigInt(pt.u+i);a+=m;S+=m*start+cycle*m*(m-1n)/2n;if(BigInt(i)<rem){a++;S+=start+m*cycle;}}
 return[a,S];
}
function stats(desc,t){let C=0n,S=0n;for(let e of desc){let L=e.fixed===null?t:BigInt(e.fixed),off=BigInt(e.slope)*t+BigInt(e.offset);const[c,s]=statsPattern(e.pt,L);C+=c;S+=s+c*off;}return[C,S];}
const translate=(desc,a,b)=>desc.map(e=>({...e,slope:e.slope+a,offset:e.offset+b}));
function decode(A,a,r,depth,targetResidue,minT=1){
 const J=depth-1,phase={target:BigInt(targetResidue),period:1n,threshold:Math.max(1,minT,Math.floor(-r/a)+1)};
 const d=A.length;const inBits=takeWord(A,d,0,J,phase);let absT=translate(inBits.desc,a,r);
 // The input specification must guarantee a nonnegative integral mask and A(2^t)<2^(dt).
 const sumAbs=A.reduce((v,x)=>add(v,q(abs(x.n),x.d)),z);phase.threshold=Math.max(phase.threshold,(sumAbs.n/sumAbs.d+1n).toString(2).length+1);
 let tp=inBits.out.map((v,i)=>shift(pmulq(v,pow2(i*r)),i*a)),te=elementary(tp,J),sp=Array.from({length:J+1},()=>[]),root=[],desc=[];
 for(let j=1;j<depth;j++){
  let se=elementary(sp,j),diff=pAdd(momentE(te,3,j),pneg(momentE(se,1,j)));
  const D=pmulq(shift(diff,-a*j),pow2(-r*j));
  const W=takeWord(D,a,r,J,phase);desc.push(...translate(W.desc,j*a,j*r));
  for(let l=1;l<=J;l++)sp[l]=pAdd(sp[l],shift(pmulq(W.out[l],pow2(l*r*j)),a*l*j));
 }
 return {phase,ordinary:desc,exceptional:absT,ordinaryPowers:sp,exceptionalPowers:tp};
}
function polynomials(result){
 const {target,period,threshold}=result.phase,start=BigInt(threshold)+residue(target-BigInt(threshold),period);
 function series(desc){const a=[0n,1n,2n,3n].map(j=>stats(desc,start+j*period));const x=[];
  for(let i=0;i<2;i++){let vals=a.map(v=>v[i]),p=[vals[0],vals[1]-vals[0],vals[2]-2n*vals[1]+vals[0]];
   if(vals[3]!==p[0]+3n*p[1]+3n*p[2]||(i===0&&p[2]!==0n))throw Error('degree');x.push(p.map(String));}return x;
 }
 return {start:String(start),period:String(period),ordinary:series(result.ordinary),exceptional:series(result.exceptional)};
}
function bitList(n){let a=[];for(let i=0;n;i++,n>>=1n)if(n&1n)a.push(i);return a;}
function numerical(A,a,r,depth,t){
 const X=pEval(A,1n<<BigInt(t));if(X.d!==1n||X.n<0n)throw Error('not an input phase');
 const R=a*t+r,stop=depth*R,mod=1n<<BigInt(stop),outside=bitList(X.n).map(e=>R+e),rhs=mom(3,outside);
 const es=Array(depth).fill(0n);es[0]=1n;let ex=[],fac=1n;
 function update(e,es){for(let i=depth-1;i>0;i--)es[i]=(es[i]+(es[i-1]<<BigInt(e)))&(mod-1n);}
 function val(d,es){let v=0n,f=1n;for(let i=0;i<depth;i++){v+=f*es[i];f*=BigInt(d+i);}return v&(mod-1n);}
 function mom(d,values){const es=Array(depth).fill(0n);es[0]=1n;for(const e of values)update(e,es);return val(d,es);}
 for(let e=R;e<stop;e++)if(((rhs-val(1,es))>>BigInt(e))&1n){ex.push(e);update(e,es);}
 if(val(1,es)!==rhs)throw Error('numeric decoder');
 return {ordinary:ex,exceptional:outside};
}
function ceilLog(n){if(n<=1n)return 0n;return BigInt((n-1n).toString(2).length);}
function areaCover(result){
 const b=polynomials(result),P=BigInt(b.period),s=BigInt(b.start);
 const oc=b.ordinary[0].map(BigInt),os=b.ordinary[1].map(BigInt),tc=b.exceptional[0].map(BigInt),ts=b.exceptional[1].map(BigInt);
 const n=tc[0],dn=tc[1],dA=os.map((x,i)=>x-ts[i]),dCount=tc[1]-oc[1];
 for(let u=0n;u<1000n;u++){
  const cu=oc[0]+u*oc[1],nu=n+u*dn;
  const d0=nu+2n>cu?nu+2n-cu:0n,d1=dCount>0n?dCount:0n,L=ceilLog(nu+2n>dn?nu+2n:dn);
  const cs=[dA[0]+u*dA[1]+u*(u-1n)/2n*dA[2]-d0*L,dA[1]+u*dA[2]-d0-d1*L-d1,dA[2]-2n*d1];
  if(cs.every(x=>x>=0n))return {phase:b,from:String(s+u*P),u:String(u),factorial:{d0:String(d0),d1:String(d1),L:String(L)},nonnegative:cs.map(String)};
 }
 return null;
}
function exactGreedy(ex){
 const wt=ex.map(e=>1n<<BigInt(e));
 function els(weights){const a=[1n];for(const w of weights){a.push(0n);for(let k=a.length-1;k>0;k--)a[k]+=a[k-1]*w;}return a;}
 function val(d,a){let v=0n,f=1n;for(let j=0;j<a.length;j++){v+=f*a[j];f*=BigInt(d+j);}return v;}
 const target=val(3,els(wt)),p=[1n],ys=[];let now=1n,lo=-1;
 while(now<target){let delta=target-now;const e=ord2(delta);if(e<=lo)throw Error('nonincreasing true decoder');lo=e;
  const w=1n<<BigInt(e);now+=w*val(2,p);p.push(0n);for(let j=p.length-1;j>0;j--)p[j]+=p[j-1]*w;ys.push(e);
 }
 if(now===target)throw Error('true collision '+ex.join(','));
 return {steps:ys.length,last:lo,bitLength:target.toString(2).length};
}
function fullInterval(){
 const A=[q(-1),z,z,q(2)],depth=6,rows=[];let period=1n;
 for(let r=0;r<Number(period);r++){
  const b=decode(A,1,0,depth,r),o=areaCover(b);if(!o)throw Error('uncovered phase '+r);
  period=period/gcd(period,b.phase.period)*b.phase.period;rows.push({r,...o});
 }
 let front=0,steps=0,last=0,largestValueBits=0,phaseBodies=0;const uncovered=[];
 for(let t=1;t<Math.max(...rows.map(q=>+q.from));t++){const row=rows[t%Number(period)];
  if(t>=+row.from)continue;const ex=Array.from({length:3*t+1},(_,i)=>t+i),v=exactGreedy(ex);uncovered.push(t);
  front++;steps+=v.steps;last=Math.max(last,v.last);largestValueBits=Math.max(largestValueBits,v.bitLength);
 }
 for(let r=0;r<rows.length;r++){
  const b=decode(A,1,0,depth,r),start=+rows[r].phase.start,per=+rows[r].phase.period;
  for(let u=0;u<3;u++){const t=start+u*per,v=numerical(A,1,0,depth,t);
   for(const side of ['ordinary','exceptional']){const y=stats(b[side],BigInt(t)),I=v[side];if(y[0]!==BigInt(I.length)||y[1]!==I.reduce((a,i)=>a+BigInt(i),0n))throw Error('independent phase body '+[r,t,side]);}phaseBodies++;
  }
 }
 return {period:String(period),rows,finite:{front,uncovered,steps,last,largestValueBits},phaseBodies};
}
function execute(){
 const interval=fullInterval(),other=[];
 const fixtures=[
  {label:'solid single layer',A:[q(-1),one],a:1,r:0,d:3,v:0},
  {label:'alternating two-scale core',A:[q(1,3),z,q(2,3)],a:1,r:0,d:4,v:0},
  {label:'other alternating phase',A:[q(1,3),z,q(2,3)],a:1,r:0,d:4,v:1},
  {label:'mixed seven-bit period',A:[q(-59,127),q(59,127)],a:1,r:0,d:3,v:0},
  {label:'negative window intercept',A:[q(3),one],a:2,r:-1,d:4,v:0}
 ];
 for(const v of fixtures){
  const b=decode(v.A,v.a,v.r,v.d,v.v),f=polynomials(b),P=BigInt(f.period),start=BigInt(f.start);let comparisons=0;
  for(let k=0n;k<4n;k++){
   const t=start+k*P;if(t>10000n)throw Error('fixture scope');
   const raw=numerical(v.A,v.a,v.r,v.d,Number(t));for(const side of ['ordinary','exceptional']){
    const s=stats(b[side],t),list=raw[side];if(s[0]!==BigInt(list.length)||s[1]!==list.reduce((x,y)=>x+BigInt(y),0n))throw Error('unrelated fixture');
    for(let j=1;j<v.d;j++){
     const qv=pEval(b[side+'Powers'][j],1n<<t),dval=list.reduce((v,i)=>v+(1n<<BigInt(i*j)),0n);
     if(qv.d!==1n||qv.n!==dval)throw Error('numerical power sum');comparisons++;
    }
   }
  }
  other.push({label:v.label,period:f.period,start:f.start,comparisons});
 }
 return {method:'exact rational periodic-block decoding with independent numerical comparisons',interval,other};
}
if(typeof module!=='undefined'&&require.main===module){const result=execute();console.log(JSON.stringify(result,null,2));}
