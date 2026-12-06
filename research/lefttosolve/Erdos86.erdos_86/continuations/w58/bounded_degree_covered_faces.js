'use strict';

function assert(v,message){if(!v)throw Error(message);}
function pop(x){let c=0;for(;x;x&=x-1)c++;return c;}
function qValue(d){let q=2;while(q<=d)q*=2;return q;}

// Coefficients are indexed by elementary-symmetric degrees (a,b).
function basis(q,d){
  const out=[];
  for(let a=0;a<q;a++)for(let b=0;b<q;b++)if(a+b<=d)out.push([a,b]);
  return out;
}
function encodeBasis(q,a,b){
  const t=new Uint8Array(q*q);
  for(let u=0;u<q;u++)for(let v=0;v<q;v++)t[u*q+v]=Number((u&a)===a&&(v&b)===b);
  return t;
}
function analyze(q,t){
  const mod=x=>x&(q-1), get=(u,v)=>t[mod(u)*q+mod(v)];
  let ones=0,fullWords=0,emptyWords=0,steps=0,parallelWords=0;
  // Enumerate prefix, middle and suffix residues of an ordered pair.
  for(const bit of t)ones+=bit;
  for(let a=0;a<q;a++)for(let b=0;b<q;b++)for(let c=0;c<q;c++){
    const lo=get(a,b+c)+get(a,b+c+1),hi=get(a+b,c)+get(a+b+1,c);
    if(lo+hi===4)fullWords++;
    if(lo+hi===0)emptyWords++;
    if((lo===2&&hi===0)||(lo===0&&hi===2))parallelWords++;
  }
  for(let h=0;h<q;h++){
    const signs=[0,1].map(e=>t.every((_,z)=>{
      if(z>=q)return true;
      return get(z,h-z)!==get(z+e,h+1-z-e);
    }));
    if(signs.some(Boolean))steps++;
  }
  return {ones,fullWords,emptyWords,parallelWords,steps};
}
function census(d){
  const q=qValue(d), base=basis(q,d), polys=base.map(([a,b])=>encodeBasis(q,a,b));
  const t=new Uint8Array(q*q);
  const divisor=2**(Math.ceil(2*(q-1)/d)-1);
  const stats={d,q,tables:2**base.length,divisor,squareFree:0,covered:0,balanced:0,
    maximalVacantCells:-1,maximizingTables:0,oneMaximizingPolynomial:null};
  for(let index=0;index<stats.tables;index++){
    if(index){const k=31-Math.clz32(index&-index);for(let j=0;j<t.length;j++)t[j]^=polys[k][j];}
    const s=analyze(q,t);
    assert(s.ones%divisor===0,'weighted divisibility');
    if(s.fullWords)continue;
    stats.squareFree++;
    assert(2*s.ones<=q*q,'half density');
    if(!s.emptyWords)stats.covered++;
    if(2*s.ones===q*q){
      assert(s.steps===q&&!s.emptyWords&&!s.parallelWords,'complementary transition');
      stats.balanced++;
    }
    if(!s.emptyWords||s.ones<stats.maximalVacantCells)continue;
    if(s.ones>stats.maximalVacantCells){
      stats.maximalVacantCells=s.ones;stats.maximizingTables=0;
      const mask=index^(index>>>1);
      stats.oneMaximizingPolynomial=base.filter((_,j)=>(mask>>>j)&1);
    }
    stats.maximizingTables++;
  }
  return stats;
}

function fastCensus(d){
 const q=qValue(d),base=basis(q,d),all=(1<<q)-1,bits=Array.from({length:all+1},(_,v)=>pop(v));
 const basisMasks=base.map(([a,b])=>Array.from({length:q},(_,h)=>{
  let s=0;
  for(let u=0;u<q;u++)if((u&a)===a&&(((h-u)&(q-1))&b)===b)s|=1<<u;
  return s;
 }));
 const sets=new Uint8Array(q);
 let cap=-1,count=0,squareFree=0,covered=0,witness=null;
 for(let k=0;k<2**base.length;k++){
  if(k){let bit=31-Math.clz32(k&-k);for(let h=0;h<q;h++)sets[h]^=basisMasks[bit][h];}
  let f=false,e=false,ones=0;
  for(let h=0;h<q;h++){
   let x=sets[h],y=sets[(h+1)&(q-1)],ry=(y>>1)|((y&1)<<(q-1));ones+=bits[x];
   if((x&y)&&(x&ry)){f=true;break;}
   if(((~(x|y))&all)&&((~(x|ry))&all))e=true;
  }
  if(f)continue;
  squareFree++;
  if(!e){covered++;continue;}
  if(ones>cap){cap=ones;count=0;let mask=k^(k>>>1);witness=base.filter((_,i)=>(mask>>i)&1);}
  if(ones===cap)count++;
 }
 return {d,q,tables:2**base.length,squareFree,covered,maximalVacantCells:cap,maximizingTables:count,oneMaximizingPolynomial:witness};
}

function middleWords(d){
 const q=qValue(d), s=Array.from({length:q},(_,u)=>u%2===0&&u!==0?1:0);
 const t=Uint8Array.from({length:q*q},(_,z)=>{
  const a=Math.floor(z/q),b=z%q;
  return s[a]^s[(a+b)&(q-1)];
 });
 return {t,q,stats:analyze(q,t)};
}
function trueDegree(q,t){
  const a=Array.from(t);
  for(let bit=1;bit<q*q;bit*=2)for(let z=0;z<a.length;z++)if(z&bit)a[z]^=a[z^bit];
  let degree=0;
  for(let z=0;z<a.length;z++)if(a[z])degree=Math.max(degree,Math.floor(z/q)+(z%q));
  return degree;
}
function sharpChecks(slow,fast){
 const checks=[];
 for(let d=1;d<=7;d++){
  const q=qValue(d), divisor=2**(Math.ceil(2*(q-1)/d)-1);
  let t;
  if([1,3,7].includes(d))t=middleWords(d).t;
  else{
   const found=d<=4?slow[d-1]:fast;
   t=new Uint8Array(q*q);
   for(const [a,b] of found.oneMaximizingPolynomial){
    const local=encodeBasis(q,a,b);for(let i=0;i<t.length;i++)t[i]^=local[i];
   }
  }
  let s=analyze(q,t);
  assert(!s.fullWords&&s.emptyWords&&s.ones===q*q/2-divisor&&trueDegree(q,t)<=d,'sharp endpoint');
  let changes=0;
  for(let a=0;a<q;a++)for(let b=0;b<q;b++){
   const shifted=Uint8Array.from(t,(_,z)=>t[((Math.floor(z/q)+a)&(q-1))*q+(((z%q)+b)&(q-1))]);
   const u=analyze(q,shifted);
   assert(u.ones===s.ones&&u.emptyWords===s.emptyWords&&u.fullWords===s.fullWords,'outside phase');
   changes++;
  }
  checks.push({d,q,maximumNumerator:s.ones,denominator:q*q,emptyResidueTriples:s.emptyWords,
    degreeOfWitness:trueDegree(q,t),exteriorShiftChecks:changes});
 }
 return checks;
}

function dyadicStep(q){
 const m=q/2;
 const b=(x,Q)=>Number((x&1)===0&&x!==0);
 const table=Uint8Array.from({length:q*q},(_,z)=>{
   const u=Math.floor(z/q), h=(u+z%q)&(q-1);
   const position=2*Math.floor(h/4)+Number((h&3)!==0);
   return b((u-position+q)&(m-1),m)^b(h,q);
 });
 const r=analyze(q,table);
 assert(r.ones===q*q/2-4 && !r.fullWords&&r.emptyWords&&trueDegree(q,table)<=q-3,'dyadic upper band');
 return {period:q,actualDegree:trueDegree(q,table),oneCells:r.ones,emptyTriples:r.emptyWords};
}


function jointGapChecks(){
 const cases=[];
 for(const [q,r] of [[2,4],[4,3],[8,2]]){
  const t=Uint8Array.from({length:q*q},(_,i)=>Number(((i*73+Math.floor(i/5)*17)%23)<11));
  const vectors=Array.from({length:q**(r+1)},(_,u)=>Array.from({length:r+1},(_,k)=>Math.floor(u/q**k)%q));
  const evaluate=(g,w,independent)=>{
   let mask=0,idx=0;
   for(let i=0;i<r;i++)for(let x=0;x<(1<<r);x++)if(!(x&(1<<i))){
    let pre=pop(x&((1<<i)-1)),post=pop(x>>(i+1));
    if(independent){
     for(let k=0;k<=i;k++)pre+=g[k];for(let k=i+1;k<=r;k++)post+=g[k];
     const leftFixed=w.slice(0,i+1).reduce((a,b)=>a+b,0),rightFixed=w.slice(i+1).reduce((a,b)=>a+b,0);
     pre+=leftFixed;post+=rightFixed;
    }else for(let k=0;k<=r;k++){if(k<=i)pre+=g[k]+w[k];else post+=g[k]+w[k];}
    if(t[(pre&(q-1))*q+(post&(q-1))])mask|=1<<idx;
    idx++;
   }
   return mask>>>0;
  };
  const zero=Array(r+1).fill(0),base=new Map();
  for(const v of vectors){let k=evaluate(v,zero,false);base.set(k,(base.get(k)||0)+1);}
  let states=0;
  for(const w of vectors){let hist=new Map();
   for(const v of vectors){const a=evaluate(v,w,true);assert(a===evaluate(v,w,false),'full frozen readout');
    hist.set(a,(hist.get(a)||0)+1);states++;}
   assert(hist.size===base.size&&[...hist].every(([k,n])=>base.get(k)===n),'full joint residue law');
  }
  cases.push({q,r,fullPatternComparisons:states,distinctPatterns:base.size});
 }
 return cases;
}

function main(){
 const direct=[1,2,3,4].map(census), fast=[1,2,3,4,5].map(fastCensus);
 for(let d=1;d<=4;d++)for(const key of ['tables','squareFree','covered','maximalVacantCells','maximizingTables'])
  assert(direct[d-1][key]===fast[d-1][key],'independent count');
 return {format:'bounded-degree-covered-faces-v1',direct,fastFive:fast[4],sharp:sharpChecks(direct,fast[4]),upperBand:[8,16,32,64].map(dyadicStep),jointGapLaws:jointGapChecks()};
}
console.log(JSON.stringify(main(),null,2));
