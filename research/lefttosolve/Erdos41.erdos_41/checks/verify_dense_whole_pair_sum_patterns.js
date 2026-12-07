"use strict";
const must=(v,m)=>{if(!v)throw Error(m);};
const mod=(x,p)=>(x%p+p)%p;
const cent=(x,p)=>{const n=mod(x,p);return n>(p-1)/2?n-p:n;};
function gaps(a){const d=new Set();for(const x of a)for(const y of a)if(x>y)d.add(x-y);return d;}
function b3(a){
 const sums=new Set();let n=0;
 for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){
   const v=a[i]+a[j]+a[k];must(Number.isSafeInteger(v),"integer precision");
   must(!sums.has(v),"nonidentical triple-sum collision");sums.add(v);n++;
 }
 return n;
}
function trial(p,F,S){
 const old=gaps(F);b3(F);
 if([...gaps(S)].some(d=>old.has(d)))return {p,F,S,compatible:false};
 const B=64*p,L=65536*p**3,used=new Set(),root=new Map();
 const listed=[0,...old,...[...old].map(v=>-v)],core=[],partners=[],wset=[],starts=[];
 const upper=t=>B*B*cent(t,p)+B*cent(t**3,p);
 for(let t=1;t<=(p-1)/2;t++){root.set(t*t%p,t);core.push(L+upper(t)+t*t%p);}
 let candidates=0,odd=0,even=0;
 for(let h=0;h<p;h++){
   const u=S.map(s=>mod(h+s,p));
   if(!u.every(v=>root.has(v*((p+1)/2)%p)))continue;
   candidates++;
   if(u.some(v=>listed.some(d=>used.has(mod(v+d,p)))))continue;
   starts.push(h);const words=[];
   for(const s of S){
     const w=4*p+h+s,y=mod(w,p)*((p+1)/2)%p,t=root.get(y),lower=w-y;
     must(!used.has(w%p)&&lower>0&&lower<6*p&&mod(lower,p)===y,"payload/field lift");
     used.add(w%p);const v=L+upper(-t)+lower;partners.push(v);words.push(core[t-1]+v);wset.push(w);
     must(core[t-1]+v===2*L+4*p+h+s,"whole pattern");
   }
   for(const x of gaps(words)){if(x%2)odd++;else even++;}
 }
 for(const d of gaps(wset))must(!old.has(d),"old gap");
 must(wset.length*F.length<=4*p,"translate packing");
 const E=[...core,...partners];must(E.every(v=>v>=60000*p**3&&v<=70000*p**3),"absolute cubic price");
 const triples=b3([...F,...E]),two=[];
 for(let i=0;i<core.length;i++)for(let j=i;j<core.length;j++)two.push(core[i]+core[j]);
 two.sort((a,b)=>a-b);let min=Number.MAX_SAFE_INTEGER;
 for(let i=1;i<two.length;i++)min=Math.min(min,two[i]-two[i-1]);must(min>60*p,"adaptive clearance");
 return {p,F,S,compatible:true,candidates,copies:starts.length,partners:partners.length,newSites:E.length,triples,odd,even,corePairGap:min};
}
function run(){
 const rows=[
  [101,[0,1,4],[0,5,7]],[149,[0,1,4,13,32],[0,5,11]],
  [197,[0,1,4,13,32],[0,5,11]],[251,[0,2,9],[0,1,4,14]],
  [293,[0,1,4,13,32],[0,5,11]],[127,[0,1,4],[0,7]],
  [127,[0,1,4],[0,5]],[149,[0,1,4,13,32],[0,4,11]],
  [251,[0,2,9],[0,1,4,11]]
 ].map(x=>trial(...x));
 const ok=rows.filter(x=>x.compatible);
 must(ok.some(x=>x.odd&&x.even)&&ok.every(x=>x.copies)&&ok.length<rows.length,"coverage");
 const total=k=>ok.reduce((v,x)=>v+x[k],0);
 return {rows,verifiedTriples:total("triples"),verifiedCopies:total("copies"),odd:total("odd"),even:total("even")};
}
console.log(JSON.stringify(run(),null,2));
