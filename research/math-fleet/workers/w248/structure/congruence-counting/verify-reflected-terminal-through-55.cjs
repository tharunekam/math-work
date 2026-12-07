'use strict';
const {reflected,evenReflected}=require('./reflected-odd-terminal.cjs');
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs');
const {fixedProfile}=require('./compact-terminal-profile.cjs');
const {nearScreen}=require('./verify-separated-paired-22.cjs');
function chartKey(A){const can=v=>v.find(x=>x)<0?v.map(x=>-x):v,iv=([a,b,c,d])=>[d,-b,-c,a],mul=([a,b,c,d],[e,f,g,h])=>can([a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h]);return A.map(x=>A.map(y=>mul(iv(x),y).join(',')).sort().join(';')).sort()[0];}
function reflectedKey(A){return chartKey(A.map(([a,b,c,d])=>[a,-b,-c,d]));}
function almostFits(Ashapes,Bshapes,budget,orientations=[1,-1]){
 const canon=a=>a.find(x=>x)<0?a.map(x=>-x):a,iv=([a,b,c,d])=>[d,-b,-c,a],mul=([a,b,c,d],[e,f,g,h])=>canon([a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h]),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 const marks=[[1,0,0,1],[0,-1,1,0],[1,1,0,1],[1,-1,0,1]];let pairs=0,fits=0;
 for(const A of Ashapes)for(const raw of Bshapes)for(const sign of orientations){
  const B=raw.map(([a,b,c,d])=>[a,sign*b,sign*c,d]),N=[...new Map(B.flatMap(y=>marks.map(h=>mul(y,h))).map(z=>[z.join(),z])).values()];
  pairs++;const yes=A.slice(0,budget+1).some(x=>N.some(y=>{const h=mul(y,iv(x)),ex=A.filter(u=>{const z=mul(h,u);
    return !N.some(t=>[-1,1].some(s=>{let d=0;for(let j=0;j<4;j++)d=gcd(d,z[j]-s*t[j]);return d===0||d>=1025;}));});return ex.length<=budget;}));
  if(yes)fits++;
 }
 return {pairs,fits};
}
function spectrum(partitions,profile,K,reflected,evenReflected){
 const cap=new Map(),rows=new Map();
 for(const [parts]of partitions)for(let i=0;i<parts.length;i++){
   const k=parts[i],max=2*K-1-parts.reduce((a,j,v)=>a+(v===i?0:profile[j]),0);
   cap.set(k,Math.max(cap.get(k)||0,max));
 }
 for(const [k,max]of cap){const f=k%2?reflected:evenReflected,r=f(k,max);rows.set(k,Object.fromEntries(Object.entries(r.rows).filter(([n,z])=>z[1]>0).map(([n,z])=>[n,z[1]])));}
 const combos=[];
 for(const [parts]of partitions){
   function visit(i,ns,used){if(i<parts.length){const k=parts[i];
     const rest=parts.slice(i+1).reduce((a,j)=>a+profile[j],0);
     for(let n=profile[k];used+n+rest<2*K;n++){if(i&&parts[i-1]===k&&n>ns[i-1])continue;visit(i+1,[...ns,n],used+n);}return;}
     const tags=new Map();for(let i=0;i<parts.length;i++){const key=[parts[i],ns[i]].join(',');tags.set(key,(tags.get(key)||0)+1);}
     for(const [tag,count]of tags){let [k,n]=tag.split(',').map(Number);if(count%2&&!rows.get(k)[n])return;}
     combos.push({parts,sizes:ns,budget:2*K-1-used});
   }
   visit(0,[],0);
 }
 return {K,classes:Object.fromEntries([...rows].sort((a,b)=>a[0]-b[0])),combos};
}
function partitions(K,profile){
 const rows=[];
 function v(rem,cap,parts,cost){if(!rem){if(parts.length>1&&cost<2*K)rows.push([parts,cost]);return;}
   for(let j=1;j<=Math.min(rem,cap);j++)v(rem-j,j,[...parts,j],cost+profile[j]);}
 v(K,K,[],0);return rows;
}
function verify(){
 const profile=fixedProfile(3,27,0).profile.map(x=>x[0]/2),all=[],cache=new Map();
 function shapes(k,n){
   const key=[k,n].join();if(!cache.has(key)){
     const q=(k%2?reflected:evenReflected)(k,n,{shapes:true}).shapes.filter(x=>x.size===n);
     cache.set(key,[...new Map(q.map(z=>[chartKey(z.A),z.A])).values()]);
   }
   return cache.get(key);
 }
 for(let K=24;K<=27;K++){
   const connected=(K%2?reflected:evenReflected)(K),raw=partitions(K,profile),spec=spectrum(raw,profile,K,reflected,evenReflected),near=[],mirror=[];
   if(connected.stats.withBoth)throw Error('connected survivor');
   for(const opt of spec.combos){
     if(opt.parts.length!==2)throw Error('unaccounted multicomponent case');
     const [k,h]=opt.parts,[c,m]=opt.sizes,b=opt.budget,hi=4+2*b;
     if(k===h){
       if(k!==13||c!==25||m!==25||b!==1||shapes(k,c).length)throw Error('unaccounted mirror case');
       for(const A of enumerateCandidates(13,false,{closedMin:25,closedMax:25,shapesOnly:true}).owned){
         const B=A.map(([a,b,c,d])=>[a,-b,-c,d]),far=almostFits([A],[B],1,[1]);
         const z=nearScreen([A],[B],13,13,25,25,3,6,[1]);
         if(far.fits||z.withBoth)throw Error('reflected partner survives');
         mirror.push({far,...z});
       }continue;
     }
     const A=shapes(k,c),B=shapes(h,m),far=k>m+b?{pairs:0,fits:0}:almostFits(A,B,b);
     const z=nearScreen(A,B,k,h,c,m,3,hi);
     if(far.fits||z.withBoth||c+b>=2*k)throw Error('unresolved component pair');
     near.push({k,c,h,m,b,hi,large:A.length,small:B.length,far,...z});
   }
   all.push({connected,raw,spec,near,mirror});
 }
 const regression=[];
 for(const [k,n]of [[2,6],[4,10],[6,12],[8,16],[10,20],[12,24],[14,27],[16,30],[18,34],[20,38],[22,41],[24,44]]){
   const original=enumerateCandidates(k,false,{closedMin:n,closedMax:n,slack:n-2*k+1,shapesOnly:true}).owned;
   const first=new Set(shapes(k,n).map(chartKey)),other=new Set(original.filter(x=>chartKey(x)===reflectedKey(x)).map(chartKey));
   const miss=[...other].filter(x=>!first.has(x)),extra=[...first].filter(x=>!other.has(x));
   if(miss.length||extra.length)throw Error('independent symmetry check');
   regression.push([k,n,original.length,first.size,other.size,miss.length,extra.length]);
 }
 return {all,regression};
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={verify,partitions,spectrum,almostFits,chartKey};
