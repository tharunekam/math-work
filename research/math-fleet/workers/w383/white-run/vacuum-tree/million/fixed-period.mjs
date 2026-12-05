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
function transitions16(){
 const next=new Uint8Array(65536*4),bits=new Uint16Array(65536*4),map=new Uint8Array(65536),reset=new Uint8Array(65536).fill(4);
 const mer=new Uint8Array(65536),rbs=new Uint8Array(1024),rbt=new Uint8Array(1024);
 for(let w=0;w<256;w++)for(let a=0;a<4;a++){let s=a,o=0;for(let j=7;j>=0;j--){o|=(s>>>1)<<j;s=(( ((w>>>j)&1)^((s>>>1)|(s&1)) )<<1)|(s>>>1);}rbs[4*w+a]=s;rbt[4*w+a]=o;}
 for(let w=0;w<65536;w++){let f=0;for(let s=0;s<4;s++){let hi=4*(w>>>8)+s,lo=4*(w&255)+rbs[hi],e=rbs[lo];next[4*w+s]=e;bits[4*w+s]=(rbt[hi]<<8)|rbt[lo];f|=e<<(2*s);}map[w]=f;if(f===0||f===85||f===170||f===255)reset[w]=f&3;
 let g=0;for(let s=0;s<4;s++)g|=((w>>>(8+2*((w>>>(2*s))&3)))&3)<<(2*s);mer[w]=g;
 }
 const fixed=Array.from({length:256},(_,f)=>[0,1,2,3].filter(s=>((f>>>(2*s))&3)===s));
 return {next,bits,map,reset,mer,fixed};
}
function fixedSeeds(p){let stack=[[Uint8Array.of(1),1]],seeds=[];while(stack.length){let [w,d]=stack.pop();for(let x of children(w)){if(x.length===p){let out=[];for(let i=0;i<p;i+=16){let u=0;for(let j=0;j<16;j++)u|=x[i+j]<<j;out.push(u);}seeds.push([out,d+1]);}else if(x.length<p)stack.push([x,d+1]);}}return seeds;}
function runFixed(p,work,limit){
 const {next,bits,map,reset,mer,fixed}=transitions16(),n=p/16;if(n!==Math.floor(n))throw Error('whole words only');
 const W=JSON.parse(JSON.stringify(work)),Q=W.stack,N0=W.visited;
 let w=new Uint16Array(n),buf=new Uint16Array(n),d=0;
 function writeFrom(v,s,k){for(let z=0;z<n;z++){k=(k+n-1)%n;const loc=4*w[k]+s;v[k]=bits[loc];s=next[loc];}}
 while((d||Q.length)&&W.visited-N0<limit){
  if(!d){let [a,h]=Q.pop();w.set(a);d=h;}
  W.visited++;W.maxDepth=Math.max(W.maxDepth,d);
  let k=0;while(k<n&&reset[w[k]]===4)k++;
  if(k<n){writeFrom(buf,reset[w[k]],k);[w,buf]=[buf,w];d++;continue;}
  let f=228;for(let j=n-1;j>=0;j--)f=mer[(map[w[j]]<<8)|f];const fs=fixed[f];
  if(!fs.length){W.outgoing++;W.events.push([d,'double',Array.from(w)]);d=0;continue;}
  if(fs.length>2)throw Error('mixed ring has three fixed preimages');
  if(fs.length===2){W.splits++;W.events.push([d,'split',Array.from(w)]);const extra=new Uint16Array(n);writeFrom(extra,fs[1],0);Q.push([Array.from(extra),d+1]);}
  writeFrom(buf,fs[0],0);[w,buf]=[buf,w];d++;
 }
 if(d)Q.push([Array.from(w),d]);return W;
}

const args=process.argv.slice(2),period=Number(args[0]||48),budget=Number(args[1]||300000);
let work={p:period,stack:fixedSeeds(period),visited:0,maxDepth:0,splits:0,outgoing:0,events:[]};
if(args[2])work=JSON.parse((await import('node:fs')).readFileSync(args[2],'utf8'));
console.log(JSON.stringify(runFixed(period,work,budget),null,2));
