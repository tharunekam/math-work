function makeQuickRegular(hist){
 const N=12,pc=new Uint8Array(4096);for(let i=1;i<4096;i++)pc[i]=1+pc[i&(i-1)];
 const cache=new Map(), ids=new Map(), pairs=[],universe=Array.from({length:4096},(_,i)=>i);
 function id(s){const key=[s.d,s.h,...s.input].join(",");if(!ids.has(key)){if(ids.size>=2048)throw Error('Signature index overflow');ids.set(key,ids.size);}return ids.get(key);}
 function pair(s,t,incoming){
   const ix=(id(s)*2048+id(t))*2+incoming;if(pairs[ix])return pairs[ix];
   const ans=[];for(let out=0;out<=1-incoming;out++){
     let lo=0,hi=0,good=true;
     for(let d=1;d<=5;d++){
       const size=hist[d]-Number(s.d===d)-Number(t.d===d),a=s.input[d]-Number(incoming&&t.d===d),b=t.input[d]-Number(out&&s.d===d);
       if(a<0||a>size||b<0||b>size){good=false;break;}
       lo+=Math.max(0,a+b-size);hi+=Math.min(a,b);
     }if(!good)continue;
     const contribution=(s.d-1)*out+(t.d-1)*incoming;
     for(let h=0;h<=Math.min(s.h,t.h);h++)for(let d=Number(s.h===2&&t.h===2&&!h);d<=4;d++){
       const common=d+4-2*h-contribution;if(lo<=common&&common<=hi)ans.push([out,h,d]);
     }
   }
   const minD=ans.reduce((a,v)=>Math.min(a,v[2]),5),minH=ans.reduce((a,v)=>Math.min(a,v[1]),3);
   const r={ans,minD,minH,outLo:ans.some(v=>!v[0])?0:1,outHi:ans.some(v=>v[0])?1:0};
   pairs[ix]=r;return r;
 }
 const masksByH=Array.from({length:5},(_,h)=>Array.from({length:5},(_,d)=>{let m=0;for(let i=0;i<=4-h;i++)for(let j=0;j<=4-d;j++)m|=1<<(5*i+j);return m;}));
 function viable(sig){
   const order=Array.from({length:N},(_,i)=>i).sort((i,j)=>sig[i].h-sig[j].h);
   const degreeMask=Array(7).fill(0);sig.forEach((s,i)=>degreeMask[s.d]|=1<<i);
   for(const i of order){const s=sig[i],H=2*s.h,D=s.d,pk=[i,...degreeMask,...s.input].join(",");
     if(!cache.has(pk))cache.set(pk,universe.filter(m=>!(m&(1<<i))&&s.input.every((n,j)=>pc[m&degreeMask[j]]===n)));
     const groups=sig.map((t,j)=>j===i?null:[pair(s,t,0),pair(s,t,1)]);
     const ok=cache.get(pk).some(m=>{
       const rows=[];let minD=0,minH=0,lo=0,hi=0;
       for(let j=0;j<N;j++)if(j!==i){const g=groups[j][m>>j&1];if(!g.ans.length)return false;
         rows.push(g);minD+=g.minD;minH+=g.minH;lo+=g.outLo;hi+=g.outHi;}
       if(minD>4||minH>H||lo>D||hi<D)return false;
       let active=new Int32Array(D+1);active[0]=1;
       for(const row of rows){const dst=new Int32Array(D+1);
         for(const [o,h,d] of row.ans){if(h>H)continue;const allowed=masksByH[h+4-H][d],sh=5*h+d;
           for(let t=o;t<=D;t++)dst[t]|=(active[t-o]&allowed)<<sh;}
         active=dst;
       }
       return !!(active[D]&(1<<(5*H+4)));
     });
     if(!ok)return false;
   }return true;
 }
 return viable;
}
module.exports={makeQuickRegular};
