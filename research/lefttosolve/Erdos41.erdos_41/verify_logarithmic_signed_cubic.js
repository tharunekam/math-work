"use strict";
function pop(x){let z=0;for(;x;x&=x-1)z++;return z;}
function choose(n,k){if(k>n)return 0;let a=1;for(let i=1;i<=k;i++)a=a*(n+1-i)/i;return a;}
function run(){
 const sites=[2,3,5,7,9,13,19,24,38], n=sites.length, all=[];
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
   const mask=(1<<i)|(1<<j)|(1<<k);
   for(let signs=0;signs<8;signs++)all.push({mask,sum:[i,j,k].reduce((z,a,b)=>z+((signs>>b&1)?1:-1)*sites[a],0)});
 }
 let splitChecks=0,clusters=0,conditional=0;
 for(const w of all){
   const input=sites.filter((_,i)=>w.mask>>i&1);
   if(Math.max(...input)<=16)continue;
   const bands=[[2,4],[4,8],[8,16]];
   if(bands.every(([l,h])=>input.some(x=>l<x&&x<=h)))throw Error("missing empty rank band");
   splitChecks++;
 }
 for(const [start,H] of [[-17,3],[-3,4],[1,1],[5,3],[7,6],[15,9],[27,12],[48,6],[59,4]]){
   const rows=all.filter(w=>start<=w.sum&&w.sum<start+H);
   const edges=[...new Set(rows.map(x=>x.mask))];
   for(let mask=0;mask<1<<n;mask++){
     const selected=edges.filter(e=>(e&mask)===e), parts=[];
     let matching=0,blocked=0;
     for(const e of selected){
       if(!(e&blocked)){matching++;blocked|=e;}
       let part=e;
       for(let k=parts.length-1;k>=0;k--)if(part&parts[k]){part|=parts[k];parts.splice(k,1);}
       parts.push(part);
     }
     let max=0;
     for(const c of parts){
       const height=pop(c);
       const choices=selected.filter(e=>(e&c)===e);
       let reached=choices[0],steps=0;
       while(reached!==c){
         const nxt=choices.find(e=>(e&reached)!==0&&(e&~reached)!==0);
         if(!nxt)throw Error("nontrivial component cannot grow");
         reached|=nxt;steps++;
       }
       if(height>3+2*steps)throw Error("growth sequence");
       max=Math.max(max,height);clusters++;
     }
     const trueRows=rows.filter(w=>(w.mask&mask)===w.mask).length;
     if(trueRows>8*choose(max,3)*matching)throw Error("component to matching");
     // The first-moment bound with all extensions categorized by old sites.
     const D=[0,0,0];const den=1<<n;
     for(let shared=mask;;shared=(shared-1)&mask){
       const a=pop(shared);
       if(a===1||a===2){
         const v=edges.filter(e=>(e&shared)===shared).reduce((z,e)=>z+(den>>pop(e&~shared)),0);
         D[a]=Math.max(D[a],v);
       }
       if(!shared)break;
     }
     const growth=edges.filter(e=>(e&mask)!==0&&(e&~mask)!==0).reduce((z,e)=>z+(den>>pop(e&~mask)),0);
     if(growth>pop(mask)*D[1]+choose(pop(mask),2)*D[2])throw Error("conditional growth expansion");
     conditional++;
   }
 }
 return {signed_three_site_words:all.length,empty_band_checks:splitChecks,component_growth_checks:clusters,exact_conditional_expansions:conditional};
}
console.log(JSON.stringify(run(),null,2));
