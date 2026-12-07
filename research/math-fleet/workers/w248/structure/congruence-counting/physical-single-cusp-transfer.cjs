'use strict';
function singleTransfer(shape,j,cap,saveSamples=false){
 const can=A=>A.find(v=>v)<0?A.map(v=>-v):A,mul=([a,b,c,d],[e,f,g,h])=>can([a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h]);
 const I=[1,0,0,1],S=[0,-1,1,0],T=[1,1,0,1],V=[1,-1,0,1],marks=[I,S,T,V],ring=[[I]],seen=new Set([I.join()]);
 for(let r=1;r<=3;r++){const nxt=[];for(const a of ring[r-1])for(const m of marks.slice(1)){const x=mul(a,m),k=x.join();if(!seen.has(k)){seen.add(k);nxt.push(x);}}ring.push(nxt);}
 const U=[...new Map(shape.flatMap(a=>marks.map(m=>{const x=mul(a,m);return[x.join(),x];}))).values()],idx=new Map(U.map((x,i)=>[x.join(),i])),keys=new Map();
 const intern=k=>{if(!keys.has(k))keys.set(k,keys.size);return keys.get(k);};
 const spheres=U.map(x=>ring.map(shell=>shell.map(w=>intern(mul(x,w).join()))));
 const stars=spheres.map(s=>[...s[0],...s[1]]),local=new Map(),index=k=>{if(!local.has(k))local.set(k,local.size);return local.get(k);};
 const nbh=stars.map(s=>s.map(index));if(local.size>96)throw Error('right mask capacity');
 const masks=nbh.map(s=>{let b=[0,0,0];for(const k of s)b[k>>>5]|=1<<(k&31);return b;});
 const pop=x=>{x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24;};
 const stats={closed:U.length,j,cap,markings:0,affordable:0,exposed:0,min:null};
 if(saveSamples)stats.samples=[];for(let ui=0;ui<U.length;ui++)for(const delta of [1,2])for(const e of [-1,1]){const u=U[ui],r=mul(u,S).join(),Y=mul(u,[1,e*(delta-1),0,1]).join(),ex=new Set([ui,idx.get(r)]);
  for(let i=0;i<=5;i++){const y=mul(u,[1,-e*i,0,1]),z=i<=3?Math.min(3,delta+i-1):delta+i>=2?1:0;
   for(let h=0;h<=z;h++)for(const w of ring[h])ex.add(idx.get(mul(y,w).join()));
  }const allowed=[];for(let i=0;i<U.length;i++)if(!ex.has(i))allowed.push(i);
  const extra=[...new Set([r,Y,mul(u,[1,e,0,1]).join()])].map(k=>local.get(keys.get(k))),A=[];function visit(k,x,y,z){if(A.length<j){for(let h=k;h<=allowed.length-j+A.length;h++){const i=allowed[h],b=masks[i];A.push(i);visit(h+1,x|b[0],y|b[1],z|b[2]);A.pop();}return;}
   stats.markings++;const ns=[x,y,z],b=masks[ui];let score=pop(x)+pop(y)+pop(z)+pop(x|b[0])+pop(y|b[1])+pop(z|b[2]);
   for(const t of extra)if(t===undefined||!((ns[t>>>5]>>>(t&31))&1))score++;
   stats.min=stats.min===null?score:Math.min(stats.min,score);if(score>cap)return;stats.affordable++;
   const shadow=new Set(A.flatMap(i=>spheres[i].slice(0,3).flat()));if(A.every(i=>spheres[i][3].some(v=>!shadow.has(v)))){stats.exposed++;if(saveSamples)stats.samples.push({u:U[ui],delta,e,A:A.map(i=>U[i]),score});}
  }visit(0,0,0,0);
 }return stats;
}
module.exports={singleTransfer};
