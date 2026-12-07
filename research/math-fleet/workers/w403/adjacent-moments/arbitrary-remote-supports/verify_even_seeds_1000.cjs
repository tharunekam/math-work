// Exact all-height even stationary seed census; standard Node.js, no packages.
// Both arithmetic reconstructions must close every branch; limits are unresolved.

class SeedReplay {
 constructor(args,cfg){
  [this.c,this.b,this.R,this.H]=args;this.args=args;this.cfg=cfg;
  this.P=cfg.P;this.depth=cfg.depth;this.N=cfg.norm;this.raw=cfg.raw;
  if(this.N*(this.N+1)/2<=this.P+4)throw Error("normal tail");
  if((this.raw+1)*(this.raw+2)/2<this.depth)throw Error("raw tail");
  this.Q=1n<<BigInt(this.P);this.MOD=(1n<<BigInt(this.depth))-1n;
  const p=Math.min(this.c,this.b+2),q=Math.max(this.c,this.b+2);
  this.factor=1n;for(let i=p+1;i<=q;i++)this.factor*=BigInt(i);
  this.small=this.c<this.b+2;this.delta=this.small?this.H-1:-this.H-1;
  this.base=[this.Q,this.Q];this.base[this.small?1:0]=(this.factor*this.Q+(1n<<BigInt(this.H))-1n)>>BigInt(this.H);
  this.falls=[];this.coef=[];this.limits=[];
  for(let side=0;side<2;side++){
   const terminal=side?this.b+2:this.c,cap=side?this.b:this.c;
   const falls=[1n];for(let j=1;j<=Math.min(this.N,cap);j++)falls.push(falls[j-1]*BigInt(terminal-j+1));
   this.falls.push(falls);
   const coeff=[1n],vals=[0];let d=side?3:1;
   for(let j=1;j<=this.raw;j++){
    const z=coeff[j-1]*BigInt(d+j-1);coeff.push(z);
    let u=z,v=0;while(!(u&1n)){u>>=1n;v++;}
    vals.push(j*(j+1)/2+v);
   }
   this.coef.push(coeff);const lim=[];let j=0;
   for(let e=0;e<=this.depth;e++){while(j<this.raw&&vals[j+1]<=e)j++;lim.push(j);}this.limits.push(lim);
  }
  this.a=this.empty();this.t=this.empty();this.add(this.a,this.R);this.add(this.t,this.R);
  this.stack=[[0,this.R+1,0,0]];this.nodes=0;this.last=0;this.open=0;this.full=0;this.hash=2166136261;this.samples=[];
 }
 empty(){return{n:[this.Q,...Array(this.N).fill(0n)],r:[1n,...Array(this.raw).fill(0n)],count:0,sum:0,bits:0n};}
 add(v,e){
  const z=BigInt(e),endN=Math.min(this.N,v.count+1),endR=Math.min(this.raw,v.count+1);
  for(let j=endN;j;j--)v.n[j]+=v.n[j-1]>>z;
  for(let j=endR;j;j--)v.r[j]=(v.r[j]+(v.r[j-1]<<z))&this.MOD;
  v.count++;v.sum+=e;v.bits|=1n<<z;
 }
 undo(v,e){
  const z=BigInt(e),endN=Math.min(this.N,v.count),endR=Math.min(this.raw,v.count);
  for(let j=1;j<=endN;j++)v.n[j]-=v.n[j-1]>>z;
  for(let j=1;j<=endR;j++)v.r[j]=(v.r[j]-(v.r[j-1]<<z))&this.MOD;
  v.count--;v.sum-=e;v.bits-=1n<<z;
 }
 norm(v,side,wantSlope){
  const f=this.falls[side];let lo=0n,slope=0n;
  for(let i=0;i<f.length&&i<=v.count;i++)if(v.n[i]){
   lo+=v.n[i]/f[i];
   if(wantSlope&&i+1<f.length)slope+=v.n[i]/f[i+1];
  }
  if(side!==(this.small?0:1)){lo=lo*this.factor>>BigInt(this.H);slope=slope*this.factor>>BigInt(this.H);}
  const error=BigInt(8*(v.count+1)+2*f.length+4);
  return [lo,lo+error,slope+error];
 }
 ceilShift(x,n){return x?((x-1n)>>BigInt(n))+1n:0n;}
 future(side,left,e,distant,slope){
  if(!left)return 0n;
  const all=this.ceilShift(slope,e-1);
  let bound=all-(all>>BigInt(left));
  if(distant>e){
   const strong=all-(all>>BigInt(left-1))+this.ceilShift(slope,distant);
   if(strong<bound)bound=strong;
  }
  if(left>1){
   const q=BigInt(side?this.b+2:this.c),den=q*q<<BigInt(2*e);
   bound+=(16n*this.base[side]+den-1n)/den;
  }
  return bound;
 }
 parity(e){
  let s=0n,t=0n;
  const a=this.a,b=this.t;
  for(let j=1;j<=Math.min(a.count,this.limits[0][e]);j++)s+=this.coef[0][j]*a.r[j];
  for(let j=1;j<=Math.min(b.count,this.limits[1][e]);j++)t+=this.coef[1][j]*b.r[j];
  return Number(((s-t)>>BigInt(e))&1n);
 }
 node(e){
  this.nodes++;this.last=Math.max(this.last,e);
  this.hash=Math.imul(this.hash^(e*65537+this.a.count*257+this.t.count),16777619)>>>0;
  const a=this.a,b=this.t,ls=this.c-a.count,lt=this.b-b.count;
  if(ls<0||lt<0)return;
  if(!ls&&a.sum-this.delta<b.sum+lt*e+lt*(lt-1)/2)return;
  if(!lt&&b.sum+this.delta<a.sum+ls*e+ls*(ls-1)/2)return;
  const [al,au0,as]=this.norm(a,0,!!ls),[bl,bu0,bs]=this.norm(b,1,!!lt);
  const excess=this.delta+b.sum-a.sum+(lt-ls)*e+(lt*(lt-1)-ls*(ls-1))/2;
  const ds=ls?e+ls-1+Math.max(0,excess):0,dt=lt?e+lt-1+Math.max(0,-excess):0;
  const au=au0+this.future(0,ls,e,ds,as),bu=bu0+this.future(1,lt,e,dt,bs);
  if(al>bu||bl>au)return;
  if(!ls&&!lt){this.full++;this.open++;if(this.samples.length<10)this.samples.push([e,a.bits.toString(),b.bits.toString(),"full"]);return;}
  if(e>=this.depth||this.nodes>=(this.cfg.budget||3000000)){this.open++;if(this.samples.length<10)this.samples.push([e,a.bits.toString(),b.bits.toString(),"limit"]);return;}
  const parity=this.parity(e);
  for(let x=1;x>=0;x--){const y=x^parity;if(x&&!ls||y&&!lt)continue;this.stack.push([1,e,x,y]);}
 }
 runChunk(limit=10000){
  const start=this.nodes;
  while(this.stack.length&&this.nodes-start<limit){
   const [kind,e,x,y]=this.stack.pop();
   if(kind===0)this.node(e);
   else if(kind===1){
    if(x)this.add(this.a,e);if(y)this.add(this.t,e);
    this.stack.push([2,e,x,y],[0,e+1,0,0]);
   }else{
    if(y)this.undo(this.t,e);if(x)this.undo(this.a,e);
   }
  }
  if(!this.stack.length){
   if(this.a.count!==1||this.t.count!==1||this.a.sum!==this.R||this.t.sum!==this.R||this.a.bits!==(1n<<BigInt(this.R))||this.t.bits!==(1n<<BigInt(this.R)))throw Error("unbalanced traversal");
  }
  return this.result();
 }
 result(){return{args:this.args,config:this.cfg,nodes:this.nodes,last:this.last,open:this.open,full:this.full,hash32:this.hash,done:!this.stack.length,pendingEvents:this.stack.length,samples:this.samples};}
 dump(){
  const cv=v=>({n:v.n.map(String),r:v.r.map(String),count:v.count,sum:v.sum,bits:String(v.bits)});
  return{args:this.args,cfg:this.cfg,a:cv(this.a),t:cv(this.t),stack:this.stack,nodes:this.nodes,last:this.last,open:this.open,full:this.full,hash:this.hash,samples:this.samples};
 }
 static restore(d){
  const x=new SeedReplay(d.args,d.cfg),cv=v=>({n:v.n.map(BigInt),r:v.r.map(BigInt),count:v.count,sum:v.sum,bits:BigInt(v.bits)});
  x.a=cv(d.a);x.t=cv(d.t);x.stack=d.stack;x.nodes=d.nodes;x.last=d.last;x.open=d.open;x.full=d.full;x.hash=d.hash;x.samples=d.samples;return x;
 }
}

class PrimaryReplay extends SeedReplay {
 constructor(args,cfg){
  super(args,cfg);
  this.a=this.primaryEmpty(0);this.t=this.primaryEmpty(1);
  this.add(this.a,this.R);this.add(this.t,this.R);
 }
 primaryEmpty(side){
  const cap=side?this.b:this.c,terminal=side?this.b+2:this.c,N=Math.min(this.N,cap);
  const n=Array(N+1).fill(0n);n[0]=side===(this.small?0:1)?this.Q:this.factor*this.Q>>BigInt(this.H);
  for(let j=1;j<=N;j++)n[j]=n[j-1]/BigInt(terminal-j+1);
  return{primary:true,side,n,r:Array(this.raw+1).fill(1n),count:0,sum:0,bits:0n};
 }
 add(v,e){
  if(!v.primary)return super.add(v,e);
  const z=BigInt(e),d=v.side?3:1;
  for(let i=0;i<this.raw;i++)v.r[i]=(v.r[i]+((v.r[i+1]*BigInt(d+i))<<z))&this.MOD;
  for(let i=0;i+1<v.n.length;i++)v.n[i]+=v.n[i+1]>>z;
  v.count++;v.sum+=e;v.bits|=1n<<z;
 }
 undo(v,e){
  if(!v.primary)return super.undo(v,e);
  const z=BigInt(e),d=v.side?3:1;
  for(let i=this.raw-1;i>=0;i--)v.r[i]=(v.r[i]-((v.r[i+1]*BigInt(d+i))<<z))&this.MOD;
  for(let i=v.n.length-2;i>=0;i--)v.n[i]-=v.n[i+1]>>z;
  v.count--;v.sum-=e;v.bits-=1n<<z;
 }
 norm(v,side,wantSlope){
  const error=BigInt(4*(v.count+1));
  return[v.n[0],v.n[0]+error+BigInt(v.count>this.N),v.n[1]+error+1n];
 }
 parity(e){return Number(((this.a.r[0]-this.t.r[0])>>BigInt(e))&1n);}
 dump(){
  const d=super.dump();d.a.primary=true;d.a.side=0;d.t.primary=true;d.t.side=1;return d;
 }
 static restore(d){
  const x=new PrimaryReplay(d.args,d.cfg),cv=v=>({primary:true,side:v.side,n:v.n.map(BigInt),r:v.r.map(BigInt),count:v.count,sum:v.sum,bits:BigInt(v.bits)});
  x.a=cv(d.a);x.t=cv(d.t);x.stack=d.stack;x.nodes=d.nodes;x.last=d.last;x.open=d.open;x.full=d.full;x.hash=d.hash;x.samples=d.samples;return x;
 }
}

function leadingCases(cap=1000){
 const fac=[1n];for(let i=1;i<=4*cap+8;i++)fac.push(fac[i-1]*BigInt(i));
 const cases=[],stats={pairs:0,canonical_difference_two:0,mod_three:0};
 for(let c=2;c<=2*cap+4;c+=2)for(let b=2;b<2*cap;b+=2){
  if(Math.min(c,b)>cap||c>2*b+4||b>2*c-2)continue;
  stats.pairs++;
  if(c===b+2){stats.canonical_difference_two++;continue;}
  if(c%3===1){stats.mod_three++;continue;}
  const p=Math.min(c,b+2),q=Math.max(c,b+2),F=fac[q]/fac[p],h=F.toString(2).length-1;
  for(const H of[h,h+1]){
   const K=1n<<BigInt(H),difference=K>F?K-F:F-K,maximum=K>F?K:F;
   if(!difference)throw Error("dyadic factorial quotient");
   for(let M=2n,R=1;BigInt(p)*M*difference<2n*maximum;M*=2n,R++){
    const pm=BigInt(p)*M,qm=BigInt(q)*M;
    if(K*(pm+1n)*(qm-2n)<F*pm*qm&&F*(qm+1n)*(pm-2n)<K*pm*qm)cases.push([c,b,R,H]);
   }
  }
 }
 cases.sort((a,b)=>a[1]-b[1]||a[0]-b[0]||a[3]-b[3]||a[2]-b[2]);
 return{cases,stats};
}
const adaptiveCases=[
 [630,326,1,2682],[392,428,1,330],[948,556,3,3721],
 [1274,850,1,4239],[768,964,4,1932],[762,1122,1,3574]
];
function precisionFor(a){
 const i=adaptiveCases.findIndex(b=>b.join(",")===a.join(","));
 return i<0?{P:768,depth:640,norm:40,raw:36}:
 i<3?{P:1536,depth:1280,norm:56,raw:50}:{P:2304,depth:2048,norm:68,raw:64};
}

function sha256(text){
 const bytes=[];for(const ch of text){const c=ch.codePointAt(0);if(c<128)bytes.push(c);else if(c<2048)bytes.push(192|(c>>6),128|(c&63));else if(c<65536)bytes.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else bytes.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}
 const length=bytes.length;bytes.push(128);while(bytes.length%64!==56)bytes.push(0);
 const bits=BigInt(length)*8n;for(let i=7;i>=0;i--)bytes.push(Number((bits>>BigInt(i*8))&255n));
 const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],rr=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let off=0;off<bytes.length;off+=64){
  const w=Array(64).fill(0);for(let i=0;i<16;i++)w[i]=(bytes[off+4*i]<<24)|(bytes[off+4*i+1]<<16)|(bytes[off+4*i+2]<<8)|bytes[off+4*i+3];
  for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=((rr(a,7)^rr(a,18)^(a>>>3))+w[i-16]+(rr(b,17)^rr(b,19)^(b>>>10))+w[i-7])|0;}
  let[a,b,c,d,e,f,g,z]=h;
  for(let i=0;i<64;i++){const t1=(z+(rr(e,6)^rr(e,11)^rr(e,25))+((e&f)^(~e&g))+k[i]+w[i])|0,t2=((rr(a,2)^rr(a,13)^rr(a,22))+((a&b)^(a&c)^(b&c)))|0;z=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}
  const v=[a,b,c,d,e,f,g,z];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}

function auditExactPrefixes(){
 let checks=0,parityChecks=0,derivativeChecks=0;
 const source=leadingCases(1000).cases;
 function direct(d,es){
  const e=[1n];for(const exponent of es){const w=1n<<BigInt(exponent);e.push(0n);for(let j=e.length-1;j;j--)e[j]+=e[j-1]*w;}
  let ans=0n,coef=1n;for(let j=0;j<e.length;j++){ans+=coef*e[j];coef*=BigInt(d+j);}return{value:ans,elementary:e};
 }
 for(let ix=0;ix<source.length;ix+=7){
  const args=source[ix],cfg=precisionFor(args),a=new PrimaryReplay(args,cfg),b=new SeedReplay(args,cfg);
  const es=[[args[2]],[args[2]]];
  for(let step=0;step<9;step++){
   if(step){for(let side=0;side<2;side++)if(es[side].length<(side?args[1]:args[0])){
    const e=args[2]+2*step+side;es[side].push(e);a.add(side?a.t:a.a,e);b.add(side?b.t:b.a,e);
   }}
   const values=es.map((v,side)=>direct(side?3:1,v));
   for(let side=0;side<2;side++){
    const v=es[side],m=v.length,q=side?args[1]+2:args[0],cap=side?args[1]:args[0],sum=v.reduce((s,x)=>s+x,0);
    const e=values[side].elementary,falls=[1n];
    for(let i=1;i<=m+Number(m<cap);i++)falls.push(falls[i-1]*BigInt(q-i+1));
    let num=0n;for(let i=0;i<=m;i++)num+=e[m-i]*(falls[m]/falls[i]);
    let den=(1n<<BigInt(sum))*falls[m];num*=a.Q;
    if(side!==(a.small?0:1)){num*=a.factor;den<<=BigInt(a.H);}
    for(const x of[a,b]){
     const state=side?x.t:x.a,[lo,hi]=x.norm(state,side,m<cap);
     if(lo*den>num||hi*den<num)throw Error("exact normalization "+[ix,step,side]);
     checks++;
    }
    if(m<cap){
     let sn=0n;for(let i=0;i<=m;i++)sn+=e[m-i]*(falls[m+1]/falls[i+1]);
     let sd=(1n<<BigInt(sum))*falls[m+1];sn*=a.Q;
     if(side!==(a.small?0:1)){sn*=a.factor;sd<<=BigInt(a.H);}
     for(const x of[a,b]){const bound=x.norm(side?x.t:x.a,side,true)[2];if(bound*sd<sn)throw Error("exact slope "+[ix,step,side]);derivativeChecks++;}
    }
   }
   for(let exponent=0;exponent<Math.min(80,cfg.depth);exponent++){
    const expected=Number(((values[0].value-values[1].value)>>BigInt(exponent))&1n);
    if(a.parity(exponent)!==expected||b.parity(exponent)!==expected)throw Error("exact parity");
    parityChecks++;
   }
  }
 }
 return{normalizationEnclosures:checks,derivativeUpperBounds:derivativeChecks,rawParityComparisons:parityChecks,failures:0};
}

function rowReceipt(r){return [...r.args,r.nodes,r.last,r.open,r.full,r.hash32,r.config.P,r.config.depth,r.config.norm,r.config.raw];}
function verifyEvenSeeds(cap=1000){
 const generated=leadingCases(cap),rows=[],totals=[0,0];let last=0;
 for(const args of generated.cases){
  const cfg=precisionFor(args),a=new PrimaryReplay(args,cfg),b=new SeedReplay(args,cfg);
  while(a.stack.length)a.runChunk(100000);
  while(b.stack.length)b.runChunk(100000);
  const ar=a.result(),br=b.result();
  if(ar.open||br.open||ar.full||br.full)throw Error("Unresolved case "+JSON.stringify({ar,br}));
  const ra=rowReceipt(ar),rb=rowReceipt(br);
  if(JSON.stringify(ra)!==JSON.stringify(rb))throw Error("Replay mismatch "+JSON.stringify({ra,rb}));
  rows.push(ra);totals[0]+=ar.nodes;totals[1]+=br.nodes;last=Math.max(last,ar.last,br.last);
 }
 return{
  cap,domain:"c,b positive even; min(c,b)<=cap; c<=2b+4; b<=2c-2",
  ...generated.stats,leading_cases:generated.cases.length,
  case_sha256:sha256(JSON.stringify(generated.cases)),
  algorithms:[
   {name:"shifted moment rows",nodes:totals[0],max_next_exponent:last,open:0,full:0},
   {name:"elementary symmetric reconstruction",nodes:totals[1],max_next_exponent:last,open:0,full:0}
  ],all_rows_identical:true,
  row_columns:["c","b","R","H","nodes","last","open","full","traversal_checksum32","precision_bits","depth","normalized_degree","raw_degree"],
  rows_sha256:sha256(JSON.stringify(rows)),rows,
  exact_prefix_audit:cap===1000?auditExactPrefixes():null
 };
}
if(typeof module!=="undefined"){
 module.exports={SeedReplay,PrimaryReplay,leadingCases,precisionFor,auditExactPrefixes,verifyEvenSeeds};
 if(require.main===module){
  const cap=process.argv[2]?Number(process.argv[2]):1000;
  if(!Number.isSafeInteger(cap)||cap<2||cap>1000)throw Error("cap must be an integer from2 through1000");
  console.log(JSON.stringify(verifyEvenSeeds(cap),null,2));
 }
}
