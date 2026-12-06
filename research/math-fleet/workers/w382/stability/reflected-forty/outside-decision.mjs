function outsideDecision(W,q,pinN=3,pin=0){
 const sw=new Set(W),C=Array.from({length:90},(_,i)=>i+1).filter(x=>!sw.has(x)),ci=new Int16Array(91),wi=new Int16Array(91);
 C.forEach((x,i)=>ci[x]=i);W.forEach((x,i)=>wi[x]=i);
 const L=C.map((_,i)=>i<25?1<<i:0),H=C.map((_,i)=>i>=25?1<<(i-25):0);
 const lo=[],hi=[],solo=W.map(()=>[]),owner=[],slo=[],shi=[],cross=W.map(()=>[]),need=41-q;
 for(let d=1;3*d<90;d++)for(let a=1;a+3*d<=90;a++){
   const row=[a,a+d,a+2*d,a+3*d],inside=row.filter(x=>sw.has(x));let l=0,h=0;
   for(const x of row)if(!sw.has(x)){l|=L[ci[x]];h|=H[ci[x]];}
   if(!inside.length){lo.push(l);hi.push(h);}
   else if(inside.length===1){const i=wi[inside[0]];solo[i].push(owner.length);owner.push(i);slo.push(l);shi.push(h);}
   else for(const x of inside)cross[wi[x]].push(...row.filter(y=>x!==y));
 }
 const incident=C.map(()=>[]),packAt=C.map(()=>[]),packN=new Uint8Array(40),hist=new Int16Array(30),dead=new Uint8Array(40);
 function sites(l,h,fn){while(l){const b=l&-l;fn(31-Math.clz32(b));l^=b;}while(h){const b=h&-h;fn(56-Math.clz32(b));h^=b;}}
 for(let i=0;i<40;i++){
  const ar=solo[i];let best=[],picked=[];
  function packs(j,l,h){if(picked.length+ar.length-j<=best.length)return;if(j===ar.length){best=picked.slice();return;}
   const e=ar[j];if(!(l&slo[e])&&!(h&shi[e])){picked.push(e);packs(j+1,l|slo[e],h|shi[e]);picked.pop();}packs(j+1,l,h);}
  packs(0,0,0);packN[i]=best.length;hist[best.length]++;
  for(const e of ar)sites(slo[e],shi[e],v=>incident[v].push(e));
  for(const e of best)sites(slo[e],shi[e],v=>packAt[v].push(e));
 }
 const kept=new Uint8Array(owner.length),cut=new Uint8Array(owner.length);
 function del(i,sgn){const list=packAt[i];for(const e of list){if(sgn===1?cut[e]++===0:--cut[e]===0){const p=owner[e];if(!dead[p])hist[packN[p]]--;packN[p]-=sgn;if(!dead[p])hist[packN[p]]++;}}}
 function keep(i,sgn){const list=incident[i];for(const e of list){if(sgn===1?++kept[e]===3:kept[e]--===3){const p=owner[e];if(sgn===1){if(dead[p]++===0)hist[packN[p]]--;}else if(--dead[p]===0)hist[packN[p]]++;}}}
 function enough(b){let k=0;for(let i=0;i<=b;i++){k+=hist[i];if(k>=need)return true;}return false;}
 const buffers=Array.from({length:52},()=>new Uint16Array(lo.length)),degreeAt=Array.from({length:52},()=>new Uint8Array(50)),inSet=new Uint8Array(91),found=[];
 let nodes=0,leaves=0,crossCalls=0;
 function attempt(opts,k,start){crossCalls++;if(!k){found.push(Array.from({length:90},(_,i)=>i+1).filter(x=>inSet[x]));return;}
  for(let j=start;j<=opts.length-k;j++){const p=opts[j],row=cross[p];let ok=true;for(let i=0;i<row.length;i+=3)if(inSet[row[i]]&&inSet[row[i+1]]&&inSet[row[i+2]]){ok=false;break;}
   if(ok){inSet[W[p]]=1;attempt(opts,k-1,j+1);inSet[W[p]]=0;}}}
 function emit(dl,dh){leaves++;const opts=[];for(let i=0;i<40;i++){let ok=true;for(const e of solo[i])if(!(dl&slo[e])&&!(dh&shi[e])){ok=false;break;}if(ok)opts.push(i);}
  if(opts.length<need)return;for(let i=0;i<50;i++)inSet[C[i]]=Number(!(dl&L[i])&&!(dh&H[i]));attempt(opts,need,0);}
 function extras(dl,dh,sl,sh,b){if(!enough(b))return;if(!b){emit(dl,dh);return;}
  while(sl){const x=sl&-sl;sl^=x;const p=31-Math.clz32(x);del(p,1);extras(dl|x,dh,sl,sh,b-1);del(p,-1);}
  while(sh){const x=sh&-sh;sh^=x;const p=56-Math.clz32(x);del(p,1);extras(dl,dh|x,0,sh,b-1);del(p,-1);}}
 function search(rows,n,dl,dh,kl,kh,b,lev){nodes++;if(!enough(b))return;
  if(!n){extras(dl,dh,33554431&~(dl|kl),33554431&~(dh|kh),b);return;}if(!b)return;
  const degree=degreeAt[lev];degree.fill(0);let usedL=0,usedH=0,packed=0,forced=-1,choice=-1,best=0;
  for(let j=0;j<n;j++){const e=rows[j];let l=lo[e]&~kl,h=hi[e]&~kh;if(!(l|h))return;
   if(!h&&(l&(l-1))===0)forced=31-Math.clz32(l);else if(!l&&(h&(h-1))===0)forced=56-Math.clz32(h);
   if(!(l&usedL)&&!(h&usedH)){usedL|=l;usedH|=h;if(++packed>b)return;}if(forced>=0)continue;
   while(l){const y=l&-l,p=31-Math.clz32(y);l^=y;if(++degree[p]>best){best=degree[p];choice=p;}}
   while(h){const y=h&-h,p=56-Math.clz32(y);h^=y;if(++degree[p]>best){best=degree[p];choice=p;}}}
  const p=forced>=0?forced:choice,v=L[p],w=H[p],next=buffers[lev+1];let t=0;
  for(let j=0;j<n;j++){const e=rows[j];if(!(lo[e]&v)&&!(hi[e]&w))next[t++]=e;}
  del(p,1);search(next,t,dl|v,dh|w,kl,kh,b-1,lev+1);del(p,-1);
  if(forced<0){keep(p,1);search(rows,n,dl,dh,kl|v,kh|w,b,lev+1);keep(p,-1);}}
 if(pinN<0||pinN>20||pin<0||pin>=2**pinN||50-q<pinN&&pin===2**pinN-1)throw Error('Invalid partition');
 let dl=0,dh=0,kl=0,kh=0,b=50-q;
 for(let i=0;i<pinN;i++)if((pin>>i)&1){dl|=L[i];dh|=H[i];del(i,1);b--;}else{kl|=L[i];kh|=H[i];keep(i,1);}
 let n=0;for(let e=0;e<lo.length;e++)if(!(lo[e]&dl)&&!(hi[e]&dh))buffers[0][n++]=e;
 if(b>=0)search(buffers[0],n,dl,dh,kl,kh,b,0);
 return {q,pinN,pin,nodes,leaves,crossCalls,found};
}
export {outsideDecision};
