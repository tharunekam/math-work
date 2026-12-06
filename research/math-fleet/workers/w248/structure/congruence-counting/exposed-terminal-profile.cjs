'use strict';
const fs=require('node:fs'),path=require('node:path');
function makeModel(r,mixed=true){
 const nodes=[{h:0,s:0,p:0},{h:0,s:0,p:1}];
 for(let h=1;h<=r;h++){nodes.push({h,s:0,p:0});if(mixed && h<=2)nodes.push({h,s:1,p:0});}
 const q=nodes.length, id=(a,b,x,y)=>((a*q+b)*q+x)*q+y;
 const states=Array.from({length:q**4},(_,i)=>[Math.floor(i/q**3),Math.floor(i/q**2)%q,Math.floor(i/q)%q,i%q]);
 const prices=states.map(([a,b,x,y])=>{
   let [A,...B]=[a,b,x,y].map(j=>nodes[j]),hs=B.map(t=>t.h),hi=Math.max(...hs),lo=Math.min(...hs);
   if(hi>A.h+1||lo<A.h-1||a!==0&&A.h!==r&&hi!==A.h+1)return -1;
   const all=[A,...B];return Number(all.some(t=>t.p||t.s))+Number(all.some(t=>t.p));
 });
 const options=states.map(([a,b,x,y])=>{let out=[];for(let[c,d,e,f]of states){let m=prices[id(a,b,x,f)],n=prices[id(b,a,y,c)];if(m>=0&&n>=0)out.push([id(c,d,b,e),id(e,f,d,a),m+n]);}return out;});
 let stock=states.map(([a,b,x,y])=>!a&&!b?nodes[x].s+2*nodes[x].p+nodes[y].s+2*nodes[y].p:9999);
 return {states,options,stock,nodes};
}
function solveModel(r,P,S,mixed=true){
 const {states,options,stock,nodes}=makeModel(r,mixed),I=9999,W=S+1,L=(P+1)*W;
 let V=stock.map(c=>{const t=new Int16Array(L);t.fill(I);t[0]=c;return t}),round=0;
 for(;round<130;round++){
   let lookup=new Map,classes=[],ids=V.map(t=>{let k=t.join();if(!lookup.has(k)){lookup.set(k,classes.length);classes.push(t);}return lookup.get(k)});
   let cache=new Map,active=classes.map(a=>{let b=[];for(let i=0;i<L;i++)if(a[i]<I)b.push([Math.floor(i/W),i%W,a[i]]);return b;});
   function conv(l,h){let key=Math.min(l,h)*classes.length+Math.max(l,h);let v=cache.get(key);if(v)return v;
    const t=new Int16Array(L);t.fill(I);
    for(let[p,s,c]of active[l])for(let[z,a,b]of active[h])if(p+z<=P&&s+a<=S){let k=(p+z)*W+s+a;if(c+b<t[k])t[k]=c+b;}
    v=[];for(let i=0;i<L;i++)if(t[i]<I)v.push([Math.floor(i/W),i%W,t[i]]);cache.set(key,v);return v;
   }
   let dedup=new Map;const next=states.map(([a,b],row)=>{
    let p=nodes[a].p+nodes[b].p,s=nodes[a].s+nodes[b].s,best=new Map;
    for(let [left,right,w]of options[row]){
      let i=ids[left],j=ids[right];if(!active[i].length||!active[j].length)continue;
      let key=Math.min(i,j)*classes.length+Math.max(i,j);if(w<(best.get(key)??I))best.set(key,w);
    }
    let opt=[...best.entries()].sort((a,b)=>a[0]-b[0]),sig=p+'|'+s+'|'+opt.join(';');if(dedup.has(sig))return dedup.get(sig);
    let out=new Int16Array(L);out.fill(I);
    for(let [key,w]of opt){for(let[i,j,v]of conv(Math.floor(key/classes.length),key%classes.length))if(i+p<=P&&j+s<=S){let z=(i+p)*W+j+s;if(w+v<out[z])out[z]=w+v;}}
    dedup.set(sig,out);return out;
   });let equal=next.every((v,i)=>v.every((x,k)=>x===V[i][k]));V=next;if(equal)break;
 }
 if(round===130)throw Error('no stabilization');
 return {round,profile:Array.from({length:P+1},(_,p)=>Array.from(V[0].slice(p*W,(p+1)*W)))};
}
function test(){
 const {round,profile}=solveModel(3,16,4,true),bad=[];
 const check=(b,w)=>{if(!b)throw Error(w);};
 for(let mass=2;mass<=32;mass+=2)for(let singles of [0,2,4]){
  if(singles>mass)continue;
  const pairs=(mass-singles)/2;
  const split=singles?Math.min(...Array.from({length:Math.floor(pairs/2)+1},(_,t)=>2*profile[t][singles/2]+profile[pairs-2*t][0])):profile[pairs][0];
  if(mass<=24||singles)check(split>=2*mass,'reflected components '+mass+','+singles);
  if(mass<=16)check(Math.max(profile[pairs][singles],mass+4*singles)>=2*mass,'unseparated pure indices');
  if(split<2*mass)bad.push([mass,singles,split]);
 }
 const file=path.resolve(__dirname,'../../enumeration/signed-sphere-polynomials-2-1024.csv');
 const rows=fs.readFileSync(file,'utf8').trim().split('\n').slice(1).map(l=>l.split(',').map(Number));
 check(rows.length===1023&&rows.every((v,i)=>v[0]===i+2),'full archived census');
 const small=rows.filter(v=>v[0]>=4&&v.at(-1)<=24);
 check(small.every(v=>v.at(-1)<=v.at(-2)),'physical small levels');
 console.log({round,finiteLevels:small.length,failedBeyondClaim:bad,pairedOnly:profile.slice(0,14).map(a=>a[0])});
}
if(require.main===module)test();
module.exports={makeModel,solveModel};
