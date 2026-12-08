"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const get=x=>JSON.parse(fs.readFileSync(path.join(__dirname,x)));
function sibGeom(pairs,first){
const rows=pairs.filter(z=>z.kind==='sibling'),gg=new Map(),left=new Set(),right=new Set(),allTips=new Set(),split=[];
let nsub=0;
for(const z of rows){const id=z.origin.join('/');if(!gg.has(id)){let t=[31n,223n,607n];for(const ref of first[z.ix].row){const q=BigInt(ref);t=t.filter(x=>(q+1n)%x!==0n);t.push(q)}for(const q of t)allTips.add(String(q));const products=[1n],resid=[1],sets=[2n];for(const p of t){const n=products.length,m=Number(p%64n);for(let k=0;k<n;k++){products.push(products[k]*p);resid.push((resid[k]*m)%64);const S=sets[k];let T=S;for(let h=1;h<64;h+=2)if(S&(1n<<BigInt(h)))T|=1n<<BigInt((h*m)%64);sets.push(T)}}nsub+=products.length;for(let k=0;k<products.length;k++)if(resid[k]===1)right.add(String(products[k]));gg.set(id,{t,products,resid,sets})}
 const {t,products,resid,sets}=gg.get(id),j=(Number(z.j)+63)%64,h=(Number(z.m)+63)%64;let inv=1;while((inv*j)%64!==1)inv+=2;const Hs=[],bit=1n<<BigInt(inv);for(let k=0;k<products.length;k++){const p=products[k],r=resid[k];if(j*r%64===1||h*r%64===1)left.add(String(p));if(j*h*r%64===1){left.add(String(-p));if(sets[k]&bit)Hs.push(String(p))}}split.push({...z,numTips:t.length,Hs});
}
const cmp=(a,b)=>BigInt(a)<BigInt(b)?-1:BigInt(a)>BigInt(b)?1:0;
return {rows:rows.length,origins:gg.size,subsets:nsub,allTips:[...allTips].sort(cmp),left:[...left].sort(cmp),right:[...right].sort(cmp),split}
}

function sibSplit(raw,first){
 const rows=raw.filter(z=>z.kind==='sibling'), cache=new Map(), rec=[];
 for(const z of rows){
  const j=Number(z.j),m=Number(z.m), all=[3n,5n,7n,19n,31n,223n,607n,...first[z.ix].row.map(BigInt)];
  let t=[31n,223n,607n];for(const v of first[z.ix].row){const q=BigInt(v);t=t.filter(p=>(q+1n)%p!==0n);t.push(q)}
  const discount=all.filter(x=>(BigInt(j)*BigInt(m))%x===0n);
  if(discount.some(x=>!t.includes(x)||(BigInt(j)*BigInt(m))%(x*x)===0n))throw Error('double used named prime');
  t=t.filter(x=>!discount.includes(x));const key=t.join(',')+'/'+(j%13312)+'/'+(m%13312);
  if(cache.has(key)){rec.push({...z,discount:discount.map(String),g:cache.get(key)});continue}
  const vals=[1n],s2=[1],s13=[1],s3=[1];
  for(const x of t){const B=vals.length;for(let i=0;i<B;i++){vals.push(vals[i]*x);s2.push((s2[i]*Number(x%1024n))%1024);s3.push((s3[i]*Number(x%3n))%3);s13.push((s13[i]*Number(x%13n))%13)}}
  const full=vals.length-1,hmap=new Map();let dyadic=0,thirteen=0;
  for(let i=0;i<vals.length;i++){
   const xu=(j-1)*s2[i]%1024;if(xu%64!==1)continue;
   const u=(j-1)*s13[i]%13;
   for(let k=full^i;;k=(k-1)&(full^i)){
    const xv=(m-1)*s2[k]%1024;
    if(xv%64===1&&(xu+xv)%1024===2){
     dyadic++;
     const v=(m-1)*s13[k]%13,mp=[1,4,3,12,9,10];let covered=0;
     for(let f=0;f<=11;f++){
      for(let e=0;e<=Math.min(f,5);e++){
       const U=(2*u*mp[e]+12)%13,V=(2*v*mp[(f-e)%6]+12)%13;
       if((U*V)%13===1){covered|=1<<f;break}
      }
     }
     if(covered){thirteen++;const mask=i|k;hmap.set(mask,(hmap.get(mask)||0)|covered)}
    }
    if(k===0)break;
   }
  }
  const g={dyadic,thirteen,entries:[...hmap].map(([mask,fc])=>({D:String(vals[mask]),fc,mod3:s3[mask]}))};
  cache.set(key,g);rec.push({...z,discount:discount.map(String),g});
 }
 return rec;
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

function easyFixedArithmetic(base,geometry,characters){const s=BigInt(base),N=(s**64n+1n)/2n,C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),cap=(N/(1n<<57n)+1n)/2n,marks=[13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n],gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};const companion=geometry.right.filter(t=>!characters.some(q=>BigInt(t)%BigInt(q)===0n)),U=[];for(let p=1n;p<=cap;p*=marks[3])for(let f=p;f<=cap;f*=marks[2])for(let v=f;v<=cap;v*=marks[1])for(let u=v;u<=cap;u*=marks[0])U.push(u);U.sort((a,b)=>a<b?-1:a>b?1:0);let count=0,residueProduct=1n;const residualHits=[],divisorHits=[],counts=[];for(const t of geometry.left){const d=BigInt(t),v=N-(2n*d+1n);residueProduct=residueProduct*(v%C)%C;}const jointGcd=gcd(C,residueProduct);if(jointGcd!==1n)for(const t of geometry.left){const k=gcd(C,N-(2n*BigInt(t)+1n));if(k!==1n)residualHits.push({D:t,gcd:String(k)})}for(const t of companion){let n=0;const d=BigInt(t),bound=cap/d;for(const u of U){if(u>bound)break;const H=d*u;if(H<=1n)continue;const p=2n*H-1n;n++;if(N%p===0n)divisorHits.push({D:t,H:String(H),p:String(p)})}counts.push({tip:t,divisions:n});count+=n}return {base,leftProducts:geometry.left.length,companionProducts:companion.length,cofactorSmoothTerms:U.length,commonCAtOne:String(gcd(C,N-1n)),leftProductResidue:String((residueProduct+C)%C),commonCAtTip:String(jointGcd),residualHits,directDivisions:count,counts,divisorHits}}

const pairs=get("../intervals.json"),first=get("../../first-symbol.json");
const all=sibGeom(pairs,first),ss=sibSplit(pairs,first),summary=get("coverage.json");
assert.equal(all.subsets,summary.tipSubsets);
assert.deepEqual(all.allTips,summary.distinctTips);
assert.equal(all.left.length,summary.leftProducts);
assert.equal(all.right.length,summary.rightProducts);
assert.equal(all.split.filter(x=>x.Hs.length).length,summary.initial64Feasible);
assert.equal(ss.filter(x=>x.g.entries.length).length,summary.dyadicAnd13Feasible);
for(const b of [13313,39937]){
  const x=easyFixedArithmetic(b,all,summary.companionDiscriminants);
  assert.deepEqual(x,get("companion-"+b+".json"));
  assert.equal(x.commonCAtOne,"1");assert.equal(x.commonCAtTip,"1");assert.deepEqual(x.divisorHits,[]);
}
const raw=rootBrackets(ss,true);
assert.deepEqual(raw,get("root-brackets.json"));
assert.equal(raw.reduce((sum,x)=>sum+x.brackets,0),20977);
assert.equal(raw.reduce((sum,x)=>sum+x.congruent,0),0);
const z=get("variable.json"),pool=[...new Set(["3","5","7","19","31","223","607",...pairs.filter(x=>x.kind==="sibling").flatMap(v=>first[v.ix].row)])];
assert.deepEqual(pool,z.lowPool);
const D=pool.reduce((a,b)=>a*BigInt(b),1n);
const pm=pairs.filter(x=>x.kind==="sibling").reduce((a,x)=>{const r=13313n+39936n*BigInt(x.hi),p=(BigInt(x.j)*r-1n)*(BigInt(x.m)*r-1n);return a>p?a:p},0n);
assert.equal(String(pm),z.pairUpper);
for(const col of z.v)for(const k of col.records){const n=(BigInt(col.base)**(2n**BigInt(k.k))+3n)/4n;let a=n,b=D;while(b)[a,b]=[b,a%b];assert.equal(String(a),k.gcd);assert.ok(n/a>pm);assert.equal(n>D*pm,k.terminal);}
console.log("Verified 445 sibling intervals, 20977 exact roots and both fixed companion layers.");
