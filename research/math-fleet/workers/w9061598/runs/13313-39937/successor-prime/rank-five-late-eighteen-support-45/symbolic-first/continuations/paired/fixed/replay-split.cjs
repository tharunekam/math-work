"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
function disjointSiblingSplits(names,options){
 const out=[];
 let t=[31n,223n,607n];for(const name of names){const q=BigInt(name);t=t.filter(x=>(q+1n)%x!==0n);t.push(q);}
 const full=(1<<t.length)-1,vals=[1n],m2=[1],m3=[1],m13=[1];
 for(const q of t){const n=vals.length,a=Number(q%1024n),b=Number(q%3n),c=Number(q%13n);for(let i=0;i<n;i++){vals.push(vals[i]*q);m2.push((m2[i]*a)&1023);m3.push(m3[i]*b%3);m13.push(m13[i]*c%13);}}
 const mod64=Array.from({length:64},()=>[]),mod1024=Array.from({length:1024},()=>[]);
 for(let k=0;k<vals.length;k++){mod64[m2[k]&63].push(k);mod1024[m2[k]].push(k);}
 const inv=x=>{let u=1;for(let k=0;k<5;k++)u=(u*(2-x*u))&1023;return u;};
 const factors=[3n,5n,7n,19n,31n,223n,607n,...names.map(BigInt)],fmap=new Map(),memo=new Map();
 function compatible(u,v){const key=13*u+v;if(fmap.has(key))return fmap.get(key);
  const pow=[1,4,3,12,9,10];let ok=0;for(let f=0;f<=11;f++)for(let e=0;e<=Math.min(f,5);e++){
   const p=(2*u*pow[e]+12)%13,q=(2*v*pow[(f-e)%6]+12)%13;if(p*q%13===1){ok|=1<<f;break;}}
  fmap.set(key,ok);return ok;}
 for(const o of options){const j=BigInt(o.j),m=BigInt(o.j2),product=j*m;
  const used=factors.filter(x=>product%x===0n);
  if(used.some(x=>!t.includes(x)||product%(x*x)===0n))throw Error("repeated or occupied tip");
  let usedMask=0;for(const x of used)usedMask|=1<<t.indexOf(x);
  const a=Number((j-1n)%1024n),b=Number((m-1n)%1024n),u13=Number((j-1n)%13n),v13=Number((m-1n)%13n);
  const key=[a,b,u13,v13,usedMask].join("/");if(memo.has(key)){out.push(memo.get(key));continue;}
  const a64=inv(a)&63,bi=inv(b),hmap=new Map();let dyadic=0,thirteen=0;
  for(const i of mod64[a64]){if(i&usedMask)continue;const target=((2-a*m2[i])*bi)&1023;if((b*target&63)!==1)throw Error("separate congruence");const u=u13*m13[i]%13;
   for(const k of mod1024[target]){if(k&(usedMask|i))continue;dyadic++;const mask=i|k,fc=compatible(u,v13*m13[k]%13);if(fc){thirteen++;hmap.set(mask,(hmap.get(mask)||0)|fc);}}}
  const value={dyadic,thirteen,entries:[...hmap].sort((a,b)=>a[0]-b[0]).map(([mask,fc])=>({D:String(vals[mask]),fc,mod3:m3[mask]}))};
  memo.set(key,value);out.push(value);}
 return out;
}
function rootBrackets(rows,doRoots=false,select=()=>true,callback=()=>{}){
 const fixed=[13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n],C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),raw=[];
 const lower=(arr,x)=>{let a=0,b=arr.length;while(a<b){const m=(a+b)>>1;if(arr[m].u<x)a=m+1;else b=m}return a};
 const root=(n,e)=>{let z=1n<<BigInt(Math.ceil(n.toString(2).length/e)),E=BigInt(e);
  while(true){const u=((E-1n)*z+n/(z**(E-1n)))/E;if(u>=z)return z;z=u}};
 const living=rows.map((z,i)=>({z,i})).filter(x=>x.z.g.entries.length);
 for(const base of fixed.slice(0,2)){
  const N=(base**64n+1n)/2n, cap=N/(1n<<104n),by=[];
  for(let u=1n;u<=cap;u*=fixed[3])for(let f=u,v=0;f<=cap;f*=fixed[2],v++)for(let b=f;b<=cap;b*=fixed[1])for(let a=b;a<=cap;a*=fixed[0])by.push({u:a,f:v});
  by.sort((a,b)=>a.u<b.u?-1:1);
  for(const {i,z} of living){
   if(!select(Number(base),i))continue;
   const lo=13313n+39936n*BigInt(z.lo),hi=13313n+39936n*BigInt(z.hi), c=4n*BigInt(z.j)*BigInt(z.m);
   if(lo<=1n<<52n||BigInt(z.j)%3n!==1n||BigInt(z.m)%3n!==1n)throw Error('source range or mod3');
   let scans=0,fpass=0,brackets=0,congruent=0,inRange=0,divisions=0,hits=[];
   for(let d=2;;d++){
    const a=N/(c*hi**BigInt(d))+1n,b=N/(c*(lo-1n)**BigInt(d));if(!b)break;
    for(const v of z.g.entries){const D=BigInt(v.D),begin=lower(by,(a+D-1n)/D),end=lower(by,b/D+1n);scans+=end-begin;
      for(let k=begin;k<end;k++){const {u,f}=by[k],idx=f<6?f:6+(f-6)%6;if((v.fc&(1<<idx))===0)continue;fpass++;
       if((Number(u%3n)*v.mod3)%3!==(d%2?2:1))continue;brackets++;
       if(!doRoots)continue;
       const h=D*u,target=N/(c*h),r=root(target,d)+1n;
       if(r%39936n!==13313n)continue;congruent++;
       if(r<lo||r>hi)continue;inRange++;divisions++;
       if(C%r===0n)hits.push({r:String(r),d,h:String(h)});
      }
    }
   }
   const result={base:String(base),i,j:z.j,m:z.m,lo:z.lo,hi:z.hi,unfiltered:scans,mod13:fpass,brackets,congruent,inRange,divisions,hits};
   raw.push(result);callback(result);
  }
 }
 return raw;
}


const dir=__dirname,pair=path.resolve(dir,".."),base=path.resolve(pair,"../../.."),read=(d,n)=>JSON.parse(fs.readFileSync(path.join(d,n),"utf8")),collect=(d,re)=>fs.readdirSync(d).filter(x=>re.test(x)).sort().flatMap(n=>read(d,n));const seeds=collect(path.join(base,"input-rows"),/^rows-\d+\.json$/),profiles=collect(pair,/^profiles-\d+\.json$/);
const start=Number(process.argv[2]),obj=read(dir,"split-"+String(start).padStart(4,"0")+".json");
let pos=0;for(const [k,p] of profiles.slice(start,start+obj.origins).entries()){const opt=p.options.filter(x=>x.kind==="sibling"),vv=disjointSiblingSplits(seeds[p.parent],opt);for(const [t,g] of vv.entries()){const h=obj.rows[pos++];assert.equal(h.origin,start+k);assert.equal(h.local,t);assert.deepEqual(h.g,g);}}
assert.equal(pos,obj.rows.length);if(process.argv[3]==="roots"){const raw=obj.rows.map(v=>{const p=profiles[v.origin],o=p.options.filter(x=>x.kind==="sibling")[v.local];return {j:o.j,m:o.j2,lo:o.firstK,hi:o.lastK,g:v.g};});assert.deepEqual(rootBrackets(raw,true),read(dir,"roots-"+String(start).padStart(4,"0")+".json"));}
console.log("Verified",start,obj.origins,obj.rows.length);
