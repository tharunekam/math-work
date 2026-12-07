import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

function coefficientModelsCompact(bound,height){
 const limit=height*bound+2;
 const least=new Int32Array(limit),kernel=new Int32Array(limit),tag=new Uint16Array(limit);
 const head=new Int32Array(bound+2),nextGroup=new Int32Array(bound+1),nextPair=new Int32Array(bound+1);
 const low=new Uint32Array(bound+2),high=new Uint32Array(bound+2),lookup=new Map();
 kernel[1]=1;
 for(let p=2;p<limit;p++)if(!least[p])for(let n=p;n<limit;n+=p)if(!least[n])least[n]=p;
 for(let n=2;n<limit;n++){
  const p=least[n],r=n/p;
  kernel[n]=r%p?kernel[r]*p:kernel[r/p];
  const h=Math.imul(p,0x9e3779b1);
  tag[n]=tag[r]^((h^(h>>>16))&1023);
 }
 for(let a=1;a<=bound;a++){
  const f=kernel[a+1],s=kernel[height*a+1],key=f*limit+s;
  nextGroup[a]=head[f];head[f]=a;
  nextPair[a]=lookup.get(key)||0;lookup.set(key,a);
  const t=tag[height*a+1];low[f]|=1<<(t&31);high[f]|=1<<(t>>>5);
 }
 const gcd=(a,b)=>{while(b){const c=a%b;a=b;b=c;}return a;};
 const raw=new Set();let classes=0,comparisons=0,passed=0;
 for(let first=1;first<=bound+1;first++){
  if(!head[first])continue;
  const divisors=[1];
  for(let n=first;n>1;){const p=least[n];n/=p;const size=divisors.length;for(let i=0;i<size;i++)divisors.push(divisors[i]*p);}
  for(const g of divisors){
   const u=first/g;if(g>u)continue;
   for(let v=u;v<=Math.floor((bound+1)/u);v++){
    if(kernel[v]!==v||gcd(v,first)!==1)continue;
    const second=g*v,third=u*v;
    if(!head[second]||!head[third])continue;
    classes++;
    for(let b=head[second];b;b=nextGroup[b])for(let c=head[third];c;c=nextGroup[c]){
     if(b===c||(second===third&&b>c))continue;
     comparisons++;
     const t=tag[height*b+1]^tag[height*c+1];
     if(!(low[first]&(1<<(t&31)))||!(high[first]&(1<<(t>>>5))))continue;
     passed++;
     const rb=kernel[height*b+1],rc=kernel[height*c+1],common=gcd(rb,rc),wanted=(rb/common)*(rc/common);
     if(wanted>=limit)continue;
     for(let a=lookup.get(first*limit+wanted)||0;a;a=nextPair[a])if(a!==b&&a!==c)raw.add([a,b,c].sort((a,b)=>a-b).join(' '));
    }
   }
  }
 }
 const rows=[];
 for(const line of raw){const abc=line.split(' ').map(Number),g=abc.reduce(gcd);rows.push([...abc.map(a=>a/g),g,g*height]);}
 return{bound,height,classes,comparisons,passed,rows};
}

function check(b,msg){if(!b)throw Error(msg);}
function abs(n){return n<0n?-n:n;}
function ceil(n,d){return (n+d-1n)/d;}
function isqrt(n){if(n<2n)return n;let q=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const h=(q+n/q)/2n;if(h>=q)return q;q=h;}}
function dot(r,s){return r.reduce((v,n,i)=>v+n*s[i],0n);}

function gcd(a,b){a=abs(a);b=abs(b);while(b){const v=a%b;a=b;b=v;}return a;}
function rat(n,d=1n){check(d!==0n,'zero denominator');if(d<0n){n=-n;d=-d;}const h=gcd(n,d);return[n/h,d/h];}
function jacobian(roots) {
 const A=-roots[1]-roots[2],B=roots[1]*roots[2];
 function normalize(x,y,z){if(z<0n){z=-z;y=-y;}const g=gcd(x,z*z),s=isqrt(g);check(s*s===g&&y%(s*g)===0n,'weighted cancellation');return[x/g,y/(s*g),z/s];}
 function add(P,Q,xOnly=false){if(!P||!Q){const v=P||Q;return v&&xOnly?[v[0],v[2]*v[2]]:v;}
  const [x,y,z]=P,[u,v,w]=Q,z2=z*z,w2=w*w,U=x*w2,V=u*z2,S=y*w2*w,R=v*z2*z;let h,n,X,Y,Z;
  if(U===V){if(S===-R)return null;n=3n*x*x+2n*A*x*z2+B*z2*z2;h=2n*y;Z=h*z;X=n*n-h*h*(2n*x+A*z2);if(xOnly)return[X,Z*Z];Y=n*(x*h*h-X)-y*h*h*h;}
  else{n=R-S;h=V-U;Z=h*z*w;X=n*n-h*h*(U+V+A*z2*w2);if(xOnly)return[X,Z*Z];Y=n*(U*h*h-X)-S*h*h*h;}
  return normalize(X,Y,Z);
 }
 function shift(x,t){const e=roots[t];if(!x)return[e,1n];const[n,d]=x,v=n-e*d;if(!v)return null;
  const u=e*v+d*(e-roots[(t+1)%3])*(e-roots[(t+2)%3]);return v>0n?[u,v]:[-u,-v];}
 return{add,shift};
}

function words(A,B,C,known,cap){
 const p=C*(B-A),q=B*(C-A),bc=B*C,J=jacobian([0n,p,q]),gs=[],marks=new Set();
 for(const x of [0n,...known]){
  const yy=(1n+A*x)*(1n+B*x)*(1n+C*x),y=isqrt(yy);if(y*y!==yy)throw Error('bad seed');
  gs.push([bc*(1n+A*x),A*bc*y,1n]);
 }
 const blocks=gs.map(P=>{const b=[null];for(let u=1;u<=cap;u++)b.push(J.add(b.at(-1),P));return b;});
 function value(z){
  if(!z||z[0]<=bc*z[1]||z[0]%(bc*z[1]))return;
  const ax=z[0]/(bc*z[1])-1n;if(ax%A)return;const x=ax/A,V=(1n+A*x)*(1n+B*x)*(1n+C*x);if(isqrt(V)**2n!==V)throw Error('bad word');marks.add(String(x));
 }
 function visit(P){const h=P&&[P[0],P[2]**2n];value(h);for(let j=0;j<3;j++)value(J.shift(h,j));}
 function walk(i,P,began){
  if(i===gs.length){visit(P);return;}
  walk(i+1,P,began);
  for(let j=1;j<=cap;j++){const Q=blocks[i][j];walk(i+1,J.add(P,Q),true);if(began)walk(i+1,J.add(P,[Q[0],-Q[1],Q[2]]),true);}
 }
 walk(0,null,false);return [...marks].map(BigInt).sort((x,y)=>x<y?-1:x>y?1:0).map(String);
}



function recoverMarks(rawRows,limit=1000000,cap=2) {
 const wordFunction=words;
 const isqrt=(n)=>{if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}};
 const primes=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83];
 const combined=new Map();
 for(const [a,b,c,...xs] of rawRows){
  const key=[a,b,c].join('/');
  if(!combined.has(key))combined.set(key,{abc:[a,b,c],marks:new Set()});
  xs.forEach(x=>combined.get(key).marks.add(String(x)));
 }
 const outputs=[],hist={},high=[];let probes=0;
 for(const row of combined.values()){
  const [a,b,c]=row.abc;
  const masks=primes.map(p=>{
   const square=new Uint8Array(p),good=new Uint8Array(p);
   for(let i=0;i<p;i++)square[i*i%p]=1;
   const aa=a%p,bb=b%p,cc=c%p;
   for(let r=0;r<p;r++)good[r]=square[((1+aa*r)*(1+bb*r)%p)*(1+cc*r)%p];
   return good;
  });
  let wheel=[0],modulus=1;
  for(let i=0;i<6;i++){
   const p=primes[i],next=[];
   for(const r of wheel)for(let value=r;value<modulus*p;value+=modulus)if(masks[i][value%p])next.push(value);
   wheel=next;modulus*=p;
  }
  const A=BigInt(a),B=BigInt(b),C=BigInt(c);
  for(const r of wheel)for(let x=r||modulus;x<=limit;x+=modulus){
   let i=6;
   while(i<primes.length&&masks[i][x%primes[i]])i++;
   if(i!==primes.length)continue;
   probes++;
   const X=BigInt(x),f=(1n+A*X)*(1n+B*X)*(1n+C*X);
   if(isqrt(f)**2n===f)row.marks.add(String(x));
  }
  const regular=c-a-b;
  if(regular>0&&regular%(a*b)===0)row.marks.add(String(regular/(a*b)));
  const seed=[...row.marks].map(BigInt).sort((a,b)=>a<b?-1:1);
  for(const x of wordFunction(A,B,C,seed.slice(0,3),cap))row.marks.add(x);
  for(const x of row.marks){
   const X=BigInt(x),f=(1n+A*X)*(1n+B*X)*(1n+C*X);
   if(X<=0n||isqrt(f)**2n!==f)throw Error('bad mark');
  }
  const result={abc:row.abc.map(String),marks:[...row.marks].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)};
  outputs.push(result);hist[result.marks.length]=(hist[result.marks.length]||0)+1;
  if(result.marks.length>=4)high.push(result);
 }
 return{models:combined.size,exactProbes:probes,hist,high,outputs};
}

function canonicalRows(rows) {
  return rows.map(row=>row.join('/')).sort();
}
function canonicalModels(rows) {
  return rows.map(row=>({
    abc:row.abc,
    marks:row.marks.slice().sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)
  })).sort((a,b)=>a.abc.join('/').localeCompare(b.abc.join('/')));
}
function verifyCase(expected,packet) {
  const raw=coefficientModelsCompact(packet.bound,expected.height);
  for(const key of ['classes','comparisons','passed']) assert.equal(raw[key],expected[key]);
  assert.deepEqual(canonicalRows(raw.rows),canonicalRows(expected.rawRows));
  const result=recoverMarks(raw.rows,packet.directInputBound,packet.wordCoefficientBound);
  assert.equal(result.models,expected.models);
  assert.equal(result.exactProbes,expected.exactProbes);
  assert.deepEqual(result.hist,expected.hist);
  assert.deepEqual(canonicalModels(result.outputs),canonicalModels(expected.outputs));
  return {
    heightRatio:[1,expected.height],
    primitiveModels:result.models,
    exactSquareTests:result.exactProbes,
    inputCounts:result.hist,
    modelsWithAtLeastFour:result.high
  };
}

const packet=JSON.parse(readFileSync(new URL('census.json',import.meta.url),'utf8'));
const distinct=new Set(packet.cases.flatMap(row=>row.outputs.map(model=>model.abc.join('/'))));
assert.equal(distinct.size,packet.distinctPrimitiveModels);
for(const expected of packet.cases) console.log(JSON.stringify(verifyCase(expected,packet)));
