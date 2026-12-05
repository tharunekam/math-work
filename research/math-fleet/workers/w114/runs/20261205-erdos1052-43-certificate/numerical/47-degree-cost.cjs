"use strict";
const fs=require("node:fs"),{DegreeReader}=require("./47-degree-replay.cjs"),lib=require("./high_horizon.cjs");
const start={level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]},excluded=new Set([23n,137n,547n]);
const ceil=(x,y)=>(x+y-1n)/y,log=x=>BigInt(x.toString(2).length-1);
const classifier=fs.readFileSync(process.argv[4],"utf8");
function table(name){
 const start=classifier.indexOf("private def "+name+" : Array ℕ := #[");
 if(start<0)throw Error("Missing "+name);
 return [...classifier.slice(start,classifier.indexOf("]",start)).matchAll(/0x[0-9a-f]+/g)].map(m=>BigInt(m[0]));
}
const factor=table("w47FactorBins"),fa=table("w47BloomA"),fb=table("w47BloomB");
const primes=[];for(let n=3;n<=499;n+=2)if(primes.every(p=>n%p!==0))primes.push(n);
const prim=primes.reduce((v,p)=>v*BigInt(p),1n),qCache=new Map();
function gcd(a,b){while(b){const x=a%b;a=b;b=x;}return a;}
function bloom(w,m,q){const k=q%BigInt(m);return !!((w[Number(k/128n)]>>(k%128n))&1n);}
function classOf(q){
 let ca=qCache.get(q);if(ca)return ca;
 if(q>13n&&[3n,5n,7n,11n,13n].some(p=>q%p===0n))ca="wheel";
 else {const g=gcd(q,prim*factor[Number(q%251n)]);
   if(g>1n&&g<q)ca="factor";
   else if(q>1n&&g!==q&&!(bloom(fa,32611,q)&&bloom(fb,32423,q)))ca="absent";
   else if(q<=1n||q>499n&&gcd(prim,q)>1n||q>=1n<<128n||q>499n&&q<=249001n)ca="slow_simple";
   else ca=lib.possiblyPrime(q)?"slow_probable":"slow_composite";
 }
 qCache.set(q,ca);return ca;
}
const corpusPath=process.env.W114_HINT_CORPUS,keys=new Map();
const leap=process.env.W114_SKIP_THREE==="1";
const a={};function add(k,n=1){a[k]=(a[k]||0)+n;}
function aligned(bound,v){
 if(v>=bound)return v;
 let k=log(ceil(bound,v)),out=v<<k;return out<bound?out*2n:out;
}
function stageLoop(name,lo,v){
 if(v>=lo)return;
 let n=0, jumps=0;while(v<lo){if(v*256n<lo){v*=256n;jumps++;}else v*=2n;n++;}
 add(name+".align_needed");add(name+".prefix_steps",n);add(name+".octets",jumps);
 if(n===1)add(name+".already_one");else add(name+".save_steps",n-1);
}
function model(st,w,native,tag,mode){
 const z=BigInt(w.z),H=BigInt(w.H),b=BigInt(st.b),cap=2n*BigInt(w.scale),lo=ceil(cap,H-1n);
 const prices=new Map(st.X.map((v,i)=>[String(v),BigInt(w.costs[i])])),xs=native.map(BigInt),n=xs.length;
 const good=(q,k)=>{
   add(k+".classifier");const cl=classOf(q);add(k+"."+cl);const probable=lib.possiblyPrime(q);
   if(corpusPath&&cl!=="wheel"){
     const v=keys.get(q)||{q:q.toString(),prime:probable,checked:0,suggest:0};
     v[k==="seek"||k==="recover"?"suggest":"checked"]++;keys.set(q,v);
   }
   return probable;
 };
 function ch(i,p,s){
   add("charge.tree");
   if(i===n){
     if(p<=1n)return;
     add("charge.groups");const v=2n*p;stageLoop("charge",z+1n,v);
     for(let t=aligned(z+1n,v);;t*=2n){add("charge.active_step");let q=t-1n;
       if(q>H||s*(q-1n)>=cap)break;
       if(good(q,"charge"))throw Error("Uncovered prime");
     }return;
   }
   ch(i+1,p,s);const fp=xs[i]*p,s2=s+prices.get(String(xs[i]));
   const q=2n*fp-1n;
   if(q>H){add("charge.h_pruned");return;}
   if(cap<=s2*((q>z?q:z)-1n)){add("charge.price_pruned");return;}
   ch(i+1,fp,s2);
 }
 ch(0,1n,0n);
 function children(i,p){
   add("child.tree");
   if(i===n){const v=2n*p;add("child.groups");stageLoop("child",b+2n,v);
     for(let t=aligned(b+2n,v);;t*=2n){add("child.active_step");const q=t-1n;if(q>=z)break;if(!excluded.has(q))good(q,"child");}return;
   }
   children(i+1,p);const q=2n*p*xs[i]-1n;if(q<z)children(i+1,p*xs[i]);
 }
 if(z>b+1n)children(0,1n);else add("child.shortcut");
 const high=z-1n>H?z-1n:H;
 if(high>=2097152n){
   function cg(i,p){add("congruence.tree");if(i===n){add("congruence.groups");return;}
     cg(i+1,p);if(6n*xs[i]*p-1n<=high)cg(i+1,p*xs[i]);
   }cg(0,1n);
 }
 function subsets(i,p,mask,count,out,type){
   add(type+".tree");
   if(i===n){if(type==="recover"&&count===0)return;add(type+".groups");
     let q=aligned(type==="recover"?z+1n:b+2n,2n*p)-1n;
     if(leap&&q%3n===0n){q=2n*q+1n;add(type+".initial_three_skipped");}
     if(leap&&q%3n!==1n)throw Error("Group containing a factor of three");
     if(q>H||(type==="recover"&&cap<=BigInt(count)*lo*(q-1n)))return;
     out.push({q,mask,count});return;
   }
   subsets(i+1,p,mask,count,out,type);
   if(2n*p*xs[i]-1n<=H)subsets(i+1,p*xs[i],mask|(1<<i),count+1,out,type);
 }
 if(tag>=3){
   let s=[];subsets(0,1n,0,0,s,"seek");s.sort((x,y)=>x.q<y.q?-1:1);let base=0,qi=0,buf=[],deg=tag-2;
   while(deg>0){let q;
     if(qi>=buf.length||(base<s.length&&s[base].q<=buf[qi]))q=s[base++].q;else q=buf[qi++];
     add("seek.pop");const following=leap?4n*q+3n:2n*q+1n;if(following<=H)buf.push(following);
     if(!excluded.has(q)&&good(q,"seek")){deg--;if(!deg&&z!==q+1n)throw Error("Recovered degree cutoff differs");}
   }
   add("seek.nth_rows");
 }
 if(mode!==3){
   let arr=[];subsets(0,1n,0,0,arr,"recover");arr.sort((x,y)=>x.q<y.q?-1:1);
   const p=xs.map(()=>lo);
   let base=0,qi=0,buf=[];
   while(qi<buf.length||base<arr.length){let g;
     if(qi>=buf.length||(base<arr.length&&arr[base].q<=buf[qi].q))g=arr[base++];else g=buf[qi++];
     add("recover.pop");let sum=0n;for(let i=0;i<n;i++)if(g.mask&(1<<i))sum+=p[i];
     if(cap<=sum*(g.q-1n))continue;
     if(!good(g.q,"recover")){const q=leap?4n*g.q+3n:2n*g.q+1n;if(q<=H)buf.push({...g,q});}
     else{
       const active=[];for(let i=0;i<n;i++)if(g.mask&(1<<i))active.push(i);
       const need=ceil(cap,g.q-1n),unit=ceil(need,BigInt(g.count));
       if(mode===0){for(const i of active)if(p[i]<unit)p[i]=unit;}
       else if(mode===4){const delta=ceil(need-sum,BigInt(g.count));for(const i of active)p[i]+=delta;}
       else{let best=active[0];for(const i of active)if(mode===2?xs[i]<xs[best]:xs[i]>xs[best])best=i;p[best]+=need-sum;}
     }
   }
   if(xs.some((q,i)=>p[i]!==prices.get(String(q))))throw Error("Price replay disagrees");
 }
}
const [source,metadata,tableFile,limit]=process.argv.slice(2),r=new DegreeReader(fs.readFileSync(source,"utf8"),JSON.parse(fs.readFileSync(metadata))),stack=[[start,null,start.X]];
let visited=0;
while(stack.length&&visited<(Number(limit)||Infinity)){
 const [st,parent,native]=stack.pop(),[bit,at,idx,next]=r.position();
 const terminal=BigInt(st.D)>=2n*lib.K(st);let tag=-1;
 if(!terminal){tag=r.symbol();r.bit=bit;}
 const w=r.step(st,parent);visited++;
 if(!w.terminal&&st.c===0){
   add("zero_nonterm");if(tag>=3)add("degree_rows");
   let mode=0;if(idx===next){mode=r.sparse[at]%4;
     if(mode===3){let j=at+1,shift=0,mask=0;for(;;){const v=r.sparse[j++];mask+=(v&127)*2**shift;if(v<128)break;shift+=7;}const lim=2**st.X.length;if(mask>=lim)mode=4+mask-lim;}
   }
   add("price_mode_"+mode);
   model(st,w,native,tag,mode);
 }
 for(let i=w.children.length-1;i>=0;i--){const ch=w.children[i],use=new Set(ch.X.map(String));
   const nx=st.c===0?[ch.b,...native.filter(x=>String(x)!==String(ch.b)&&use.has(String(x))).reverse()]:ch.X;
   stack.push([ch,w.z,nx]);
 }
}
if(corpusPath)fs.writeFileSync(corpusPath,Array.from(keys.values(),v=>JSON.stringify(v)).join("\n")+"\n");
console.log(JSON.stringify({visited,complete:!stack.length,counts:a}));
