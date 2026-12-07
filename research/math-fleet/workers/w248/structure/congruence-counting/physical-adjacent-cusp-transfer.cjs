'use strict';
function adjacentTransfer(shape,j,cap,samples=false){
 const can=A=>A.find(v=>v)<0?A.map(v=>-v):A,mul=([a,b,c,d],[e,f,g,h])=>can([a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h]);
 const I=[1,0,0,1],S=[0,-1,1,0],T=[1,1,0,1],V=[1,-1,0,1],marks=[I,S,T,V],ring=[[I]],seen=new Set([I.join()]);
 for(let r=1;r<=3;r++){const nxt=[];for(const a of ring[r-1])for(const m of marks.slice(1)){const x=mul(a,m),k=x.join();if(!seen.has(k)){seen.add(k);nxt.push(x);}}ring.push(nxt);}
 const U=[...new Map(shape.flatMap(a=>marks.map(m=>{const x=mul(a,m);return[x.join(),x];}))).values()],idx=new Map(U.map((x,i)=>[x.join(),i])),keys=new Map();
 const intern=k=>{if(!keys.has(k))keys.set(k,keys.size);return keys.get(k);};
 const spheres=U.map(x=>ring.map(shell=>shell.map(w=>intern(mul(x,w).join()))));
 // Right stars use dense local indices; three-step exposure uses the full chart identifiers.
 const stars=spheres.map(s=>[...s[0],...s[1]]),local=new Map(),index=k=>{if(!local.has(k))local.set(k,local.size);return local.get(k);};
 const nbh=stars.map(s=>s.map(index));if(local.size>90)throw Error('right-star mask capacity');
 const masks=nbh.map(s=>{let b=[0,0,0];for(const k of s)b[k>>>5]|=1<<(k&31);return b;});
 const pop=x=>{x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24;};
 const choose=(n,k)=>{let v=1;for(let i=0;i<k;i++)v=v*(n-i)/(i+1);return Math.round(v);};
 const sum={closed:U.length,adjacencies:0,markings:0,distance:0,affordable:0,exposed:0,min:null};
 for(let ui=0;ui<U.length;ui++)for(const e of [-1,1]){
  const u=U[ui],v=mul(u,[1,e,0,1]),vi=idx.get(v.join());if(vi===undefined)continue;sum.adjacencies++;sum.markings+=choose(U.length-2,j);
  const ru=mul(u,S).join(),rv=mul(v,S).join(),allowed=[];
  const forbidden=new Set([ui,vi,idx.get(ru),idx.get(rv)]);
  for(let t=0;t<=3;t++){const y=mul(u,[1,-e*t,0,1]);
   for(let r=0;r<=Math.min(3,1+t);r++)for(const w of ring[r])forbidden.add(idx.get(mul(y,w).join()));
  }
  for(let i=0;i<U.length;i++)if(!forbidden.has(i))allowed.push(i);
  const extra=[ru,rv,v.join(),mul(v,[1,e,0,1]).join()].map(k=>local.get(keys.get(k))),both=masks[ui].map((x,h)=>x|masks[vi][h]);
  const A=[];function visit(k,x,y,z){if(A.length<j){for(let h=k;h<=allowed.length-j+A.length;h++){const i=allowed[h],b=masks[i];A.push(i);visit(h+1,x|b[0],y|b[1],z|b[2]);A.pop();}return;}
   sum.distance++;const ns=[x,y,z];let score=pop(x)+pop(y)+pop(z)+pop(x|both[0])+pop(y|both[1])+pop(z|both[2]);
   for(const t of extra)if(t===undefined||!((ns[t>>>5]>>>(t&31))&1))score++;
   sum.min=sum.min===null?score:Math.min(sum.min,score);if(score>cap)return;sum.affordable++;
   const shadow=new Set(A.flatMap(i=>spheres[i].slice(0,3).flat()));if(A.every(i=>spheres[i][3].some(v=>!shadow.has(v)))){sum.exposed++;if(samples)(sum.samples??=[]).push({u,v,e,A:A.map(i=>U[i]),score});}
  }visit(0,0,0,0);
 }return sum;
}
module.exports={adjacentTransfer};
