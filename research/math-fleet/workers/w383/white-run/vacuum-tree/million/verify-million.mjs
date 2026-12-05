function children(y) {
  const m=y.length;
  function step(s,i){return ((y[i]^((s>>1)|(s&1)))<<1)|(s>>1)}
  const b=[0,1,2,3];
  for(let i=m-1;i>=0;i--) for(let a=0;a<4;a++) b[a]=step(b[a],i);
  const seen=new Set(),ws=[];
  for(let a=0;a<4;a++){
    const orbit=[], map=[-1,-1,-1,-1]; let s=a;
    while(map[s]<0){map[s]=orbit.length;orbit.push(s);s=b[s];}
    const cyc=orbit.slice(map[s]);const tag=Math.min(...cyc);
    if(seen.has(tag))continue;seen.add(tag);
    const n=m*cyc.length,x=new Uint8Array(n);let c=tag;
    for(let j=n-1;j>=0;j--){x[j]=c>>1;c=step(c,j%m)}
    if(c!==tag)throw Error("cyclic state");
    for(let j=0;j<n;j++)if((x[(j+n-1)%n]^(x[j]|x[(j+1)%n]))!==y[j%m])throw Error("forward mismatch");
    ws.push(x);
  }return ws;
}

function enumerate(depth,periodCap=Infinity){
 const tr=new Uint8Array(1024),out=new Uint8Array(1024),compose=new Uint8Array(65536);
 const leading=new Uint8Array(256),trailing=new Uint8Array(256),inner=new Uint8Array(256);
 for(let b=0;b<256;b++){
   for(let s0=0;s0<4;s0++){let s=s0,x=0;for(let j=7;j>=0;j--){x+=(s>>1)<<j;s=((((b>>j)&1)^((s>>1)|(s&1)))<<1)|(s>>1);}tr[4*b+s0]=s;out[4*b+s0]=x;}
   for(let f=0;f<256;f++){let g=0;for(let s=0;s<4;s++)g|=tr[4*b+((f>>(2*s))&3)]<<(2*s);compose[256*b+f]=g;}
   let v=b.toString(2).padStart(8,'0'),left=v.match(/0*$/)[0].length,right=v.match(/^0*/)[0].length;
   leading[b]=left;trailing[b]=right;inner[b]=Math.max(0,...v.split('1').map(x=>x.length));
 }
 const cycles=Array.from({length:256},(_,f)=>{const C=[];for(let a=0;a<4;a++){let x=a,S=[],seen=0;while(!(seen&(1<<x))){seen|=1<<x;S.push(x);x=(f>>(2*x))&3;}const q=S.slice(S.indexOf(x));if(Math.min(...q)===a)C.push([a,q.length]);}return C;});
 function pack(x){let a=new Uint8Array(x.length/8);for(let j=0;j<x.length;j++)a[j>>3]|=x[j]<<(j&7);return a;}
 function gap(w){let curr=0,mark=0,i=0;while(i<w.length&&w[i]===0)i++;
   if(i===w.length)throw Error('zero on strict tree');
   for(let j=0;j<w.length;j++){let c=w[(i+j)%w.length];mark=Math.max(mark,curr+leading[c],inner[c]);curr=c===0?curr+8:trailing[c];}
   return Math.max(mark,curr+leading[w[i]]);
 }
 function kids(w,m){if(m<24){return children(w).map(x=>[x.length>=24?pack(x):x,x.length]);}
   let f=228;for(let i=w.length-1;i>=0;i--)f=compose[256*w[i]+f];
   const ans=[];for(let [initial,rep] of cycles[f]){let s=initial,u=new Uint8Array(rep*w.length);
     for(let r=rep-1;r>=0;r--)for(let j=w.length-1;j>=0;j--){let idx=4*w[j]+s;u[r*w.length+j]=out[idx];s=tr[idx];}
     if(s!==initial)throw Error('does not close');
     ans.push([u,m*rep]);
   }return ans;
 }
 let front=[[Uint8Array.of(1),1]],configs=1,classes=0,maxgap=0,maxP=0,newG=[],newP=[],checkpoints=[],byPeriod={},terminal=0,done=0;
 for(let t=1;t<=depth&&front.length;t++){let next=[];for(let [w,m] of front){classes++;configs+=m;byPeriod[m]=(byPeriod[m]||0)+1;
   let g;if(m>=24)g=gap(w);else {let bits=Array.from(w).join('');g=Math.min(m,Math.max(...(bits+bits).split('1').map(x=>x.length)));}
   if(g>maxgap){maxgap=g;newG.push([t,m,g])}if(m>maxP){maxP=m;newP.push([t,m])}
   if(t<depth)for(let [u,p] of kids(w,m)){if(p<=periodCap)next.push([u,p]);else terminal++;}
 }done=t;if(t===depth||t%100000===0||(!next.length&&t<depth))checkpoints.push({t,classes,configs,maxgap,maxP,frontier:front.length});
 front=next;}return {depth:done,requested:depth,periodCap:Number.isFinite(periodCap)?periodCap:null,classes,configs,maxgap,maxP,newG,newP,terminal,byPeriod,checkpoints};
}

const n=Number(process.argv[2]||1000000),p=process.argv[3]?Number(process.argv[3]):Infinity;
if(!Number.isSafeInteger(n)||n<1)throw Error('positive integral depth required');
console.log(JSON.stringify(enumerate(n,p),null,2));
