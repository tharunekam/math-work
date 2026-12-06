'use strict';
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
// Each unordered labelled binary tree is generated once by the two complementary
// submasks in increasing order. At a cutoff, commute the polynomial factors,
// drop constant ones, and truncate unseen coefficients. Keep exact tree counts
// and a minimum-variable representative for each (weight, visible profile).
function profiles(cut,rootWeight=10080) {
 const D=Array.from({length:512},()=>new Map());
 for(let i=0;i<9;i++)D[1<<i].set(String(i+1),{w:i+1,f:[],v:0,t:String(i+1),count:1,minCount:1});
 const encode=(w,len)=>w*(cut+2)+Math.min(len,1+Math.floor(cut/w));
 for(let mask=1;mask<512;mask++)for(let l=(mask-1)&mask;l;l=(l-1)&mask){
   const r=mask^l;if(!r||l>r)continue;
   for(const a of D[l].values())for(const b of D[r].values()){
     const L=a.w/gcd(a.w,b.w)*b.w,w=2*L;
     if(rootWeight&&rootWeight%w)continue;
     if(mask===511&&rootWeight&&w!==rootWeight)continue;
     const f=[...a.f,...b.f];
     if(a.w<=cut&&L>a.w)f.push(encode(a.w,L/a.w));
     if(b.w<=cut&&L>b.w)f.push(encode(b.w,L/b.w));
     f.sort((x,y)=>x-y);
     const key=w+'|'+f.join(','),v=a.v+b.v+L/a.w+L/b.w-2,
       count=a.count*b.count,minCount=a.minCount*b.minCount;
     const old=D[mask].get(key);
     if(!old)D[mask].set(key,{w,f,v,t:'('+a.t+','+b.t+')',count,minCount});
     else{
       old.count+=count;
       if(v<old.v){old.v=v;old.minCount=minCount;old.t='('+a.t+','+b.t+')';}
       else if(v===old.v)old.minCount+=minCount;
     }
   }
 }
 return [...D[511].values()].map(z=>({...z,f:z.f.map(c=>[Math.floor(c/(cut+2)),c%(cut+2)])}));
}
module.exports={profiles,gcd};
