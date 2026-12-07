'use strict';

// The boundary state (a,b,x,y) records the two sites on the parent edge
// and the nearest exterior sites. Each site carries height, paired and
// split data. A legal nonboundary positive height must step inward.
function splitProfile(radius,P,S,complete=true){
 if(radius!==3)throw Error("the recorded outward and inward heights require radius three");
 const nodes=[{h:0,s:0,p:0},{h:0,s:0,p:1}];
 for(let h=1;h<=radius;h++){
   nodes.push({h,s:0,p:0});
   if(h<=2)nodes.push({h,s:1,p:0});
 }
 const q=nodes.length,n=q**4,W=S+1,L=(P+1)*W,inf=9999;
 const index=(a,b,x,y)=>((a*q+b)*q+x)*q+y;
 const states=Array.from({length:n},(_,i)=>[Math.floor(i/q**3),Math.floor(i/q**2)%q,Math.floor(i/q)%q,i%q]);
 const price=states.map(([a,b,x,y])=>{
   const center=nodes[a],inside=[b,x,y].map(i=>nodes[i].h);
   const hi=Math.max(...inside),lo=Math.min(...inside);
   if(hi>center.h+1||lo<center.h-1||a!==0&&center.h!==radius&&hi!==center.h+1)return -1;
   const labels=[a,b,x,y].map(i=>nodes[i]);
   if(center.s){
     const turn=nodes[b],horiz=[nodes[x],nodes[y]];
     if(turn.h!==1||turn.s)return -1;
     const outward=horiz.find(t=>t.h<=1),inward=horiz.find(t=>t.h===center.h+1);
     if(!outward||!inward||center.h===2&&outward.h!==1)return -1;
     if(complete&&outward.h===0&&!outward.p)return -1;
   }
   const hasSplit=labels.some(v=>v.s),hasPair=labels.some(v=>v.p);
   return Number(hasSplit||hasPair)+Number(hasPair||hasSplit&&center.h<=1);
 });
 const opt=states.map(([a,b,x,y])=>{
   const codes=[];
   for(const[c,d,e,f]of states){
     let left=price[index(a,b,x,f)],right=price[index(b,a,y,c)];
     if(left>=0&&right>=0)codes.push(5*(n*index(c,d,b,e)+index(e,f,d,a))+left+right);
   }
   return Uint32Array.from(codes);
 });
 function fresh(){const a=new Uint16Array(L);a.fill(inf);return a;}
 let last=states.map(([a,b,x,y])=>{
   let v=fresh();if(!a&&!b&&(!complete||!nodes[x].s&&!nodes[y].s))v[0]=2*Number(nodes[x].s||nodes[x].p)+2*Number(nodes[y].s||nodes[y].p);return v;
 });
 for(let round=0;round<130;round++){
   const keys=new Map(),rows=[],ids=last.map(v=>{
     const key=v.join();if(!keys.has(key)){keys.set(key,rows.length);rows.push(v);}return keys.get(key);
   });
   const K=rows.length,active=rows.map(v=>Array.from(v.keys()).filter(i=>v[i]<inf)),sums=new Map();
   function convolution(code){
     if(sums.has(code))return sums.get(code);
     const l=Math.floor(code/K),r=code%K,v=fresh();
     for(const i of active[l])for(const j of active[r]){
       if(i%W+j%W<=S&&i+j<L&&rows[l][i]+rows[r][j]<v[i+j])v[i+j]=rows[l][i]+rows[r][j];
     }
     sums.set(code,v);return v;
   }
   const normalized=new Map(),next=states.map(([a,b],i)=>{
     const p=nodes[a].p+nodes[b].p,s=nodes[a].s+nodes[b].s,choices=new Map();
     for(const k of opt[i]){
       const t=Math.floor(k/5),w=k%5,l=ids[Math.floor(t/n)],r=ids[t%n];
       if(!active[l].length||!active[r].length)continue;
       const pair=Math.min(l,r)*K+Math.max(l,r);
       if(w<(choices.get(pair)??inf))choices.set(pair,w);
     }
     const entries=[...choices].sort((a,b)=>a[0]-b[0]),key=p+'|'+s+'|'+entries.join(';');
     if(normalized.has(key))return normalized.get(key);
     const v=fresh(),offset=p*W+s;
     for(const [pair,weight] of entries){
       const sum=convolution(pair);
       for(let j=0;j+offset<L;j++)if(j%W+s<=S && sum[j]+weight<v[j+offset])v[j+offset]=sum[j]+weight;
     }
     normalized.set(key,v);return v;
   });
   if(next.every((v,i)=>v.every((x,j)=>x===last[i][j]))){
     return {round,profile:Array.from({length:P+1},(_,p)=>Array.from(next[0].slice(p*W,(p+1)*W)))};
   }
   last=next;
 }
 throw Error('profile did not stabilize');
}
module.exports={splitProfile};
