function cloneOK(s,t,out,rev,b,delta){
 const a=s.input.reduce((n,x)=>n+x,0),blank=11-s.d-a;
 const pair=out?1:rev?0:-1,twice=out?2:rev?0:-3;
 return s.d-blank-pair<=6-delta&&t.h-s.h+b+2*s.d-3*blank-twice<=2*(6-delta);
}
function solveRegular(sig,deep=false){
 const n=12,FULL=4095,pts=Array.from({length:n},(_,i)=>i),cnt=new Uint8Array(4096);
 for(let m=1;m<=FULL;m++)cnt[m]=1+cnt[m&(m-1)];
 const degs=Array(7).fill(0);for(const i of pts)degs[sig[i].d]|=1<<i;
 const initial=sig.map((s,i)=>{let list=[];for(let m=0;m<=FULL;m++)if(!(m&(1<<i))&&s.input.every((c,j)=>cnt[m&degs[j]]===c))list.push(m);return list;});
 const types=Array.from({length:144},()=>new Int32Array(48));
 for(const i of pts)for(const j of pts)if(i!==j)for(let a=0;a<2;a++)for(let b=0;b<2;b++){
   if(a&&b)continue;const s=sig[i],t=sig[j],arr=types[i*12+j];
   for(let f=0;f<=10;f++)for(let h=0;h<=Math.min(s.h,t.h);h++){
     let d=f-4+2*h;if(d>=Number(s.h===2&&t.h===2&&!h)&&d<=4&&cloneOK(s,t,a,b,h,d)&&cloneOK(t,s,b,a,h,d))arr[12*(2*b+a)+f]|=1<<(h*5+d);
   }
 }
 const caps=Array.from({length:5},(_,H)=>Array.from({length:15},(_,t)=>{const b=Math.floor(t/5),d=t%5;let mask=0;for(let i=0;i<=H-b;i++)for(let j=0;j<=4-d;j++)mask|=1<<(5*i+j);return mask;}));
 let nodes=0,rounds=0,maskTests=0,cliqueCuts=0;const options=new Map();
 function opts(m0,m1){
   const key=m0+32768*m1;if(options.has(key))return options.get(key);const arr=[];
   let loD=5,loH=3,hiD=-1,hiH=-1;
   for(let o=0;o<2;o++){let mask=o?m1:m0;while(mask){const t=31-Math.clz32(mask&-mask);mask&=mask-1;arr.push(16*o+t);loD=Math.min(loD,t%5);hiD=Math.max(hiD,t%5);loH=Math.min(loH,Math.floor(t/5));hiH=Math.max(hiH,Math.floor(t/5));}}
   const q={arr,loD,loH,hiD,hiH,loO:m0?0:1,hiO:m1?1:0};options.set(key,q);return q;
 }
 function supported(i,b,dom){
   maskTests++;const D=sig[i].d,H=2*sig[i].h,groups=[];let loD=0,loH=0,loO=0,hiD=0,hiH=0,hiO=0;
   for(let j=0;j<n;j++)if(i!==j){const rev=b>>j&1,tab=types[i*12+j];let m0=0,m1=0;const fd=(sig[j].d-1)*rev;
     for(const c of dom[j]){const o=c>>i&1,common=cnt[b&c];if(o){if(!rev)m1|=tab[12+common+sig[i].d-1];}else m0|=tab[24*rev+common+fd];}
     if(!(m0|m1))return false;const g=opts(m0,m1);loD+=g.loD;loH+=g.loH;loO+=g.loO;hiD+=g.hiD;hiH+=g.hiH;hiO+=g.hiO;
     if(loD>4||loH>H||loO>D)return false;groups.push(g);
   }
   if(hiD<4||hiH<H||hiO<D)return false;let active=new Int32Array(D+1),next=new Int32Array(D+1);active[0]=1;
   for(const g of groups){next.fill(0);for(const e of g.arr){const o=e>>4,t=e&15,valid=caps[H][t];
       for(let k=o;k<=D;k++)next[k]|=(active[k-o]&valid)<<t;}
     [active,next]=[next,active];}
   return !!(active[D]&(1<<(5*H+4)));
 }
 function necessaryHoles(dom){
   const may=dom.map(ds=>ds.reduce((p,m)=>p|m,0)),mustH=new Set(),inc=Array(12).fill(0);
   function possibleFork(a,b,c){return (may[b]&may[c]&(1<<a))||(may[a]&may[c]&(1<<b))||(may[a]&may[b]&(1<<c));}
   for(let a=0;a<9;a++)for(let b=a+1;b<10;b++)for(let c=b+1;c<11;c++){
     if(possibleFork(a,b,c))continue;
     for(let d=c+1;d<12;d++){
       if(possibleFork(a,b,d)||possibleFork(a,c,d)||possibleFork(b,c,d))continue;
       const q=[a,b,c,d],z=q.filter(i=>sig[i].h===0);
       if(z.length>=2)return false;
       if(z.length===1){let m=0;for(const i of q)if(i!==z[0])m|=1<<i;
          if(!mustH.has(m)){mustH.add(m);if(mustH.size>5)return false;for(const i of q)if(i!==z[0]&&++inc[i]>sig[i].h)return false;}}
     }
   }return true;
 }
 function search(dom){
   nodes++;for(;;){let change=false;rounds++;const order=pts.slice().sort((x,y)=>sig[x].h-sig[y].h||dom[x].length-dom[y].length);
     for(const i of order){const ds=dom[i],newDs=ds.filter(b=>supported(i,b,dom));if(!newDs.length)return false;if(newDs.length!==ds.length)change=true;dom[i]=newDs;}
     if(!necessaryHoles(dom)){cliqueCuts++;return false;}if(!change)break;
   }
   if(!deep)return dom;let best=-1;for(const i of pts)if(dom[i].length>1&&(best<0||dom[i].length<dom[best].length))best=i;
   if(best<0)return dom;for(const m of dom[best]){const t=dom.slice();t[best]=[m];const z=search(t);if(z)return z;}return false;
 }
 const answer=search(initial);return {possible:!!answer,nodes,rounds,maskTests,cliqueCuts,domains:answer?answer.map(x=>x.length):null,assignment:answer&&deep?answer.map(x=>x[0]):null};
}
module.exports={solveRegular};
