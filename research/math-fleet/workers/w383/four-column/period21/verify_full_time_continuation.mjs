function frontier(start,lo,hi,keep) {
 const P=21,lead=1048576;
 let now=start, history={};
 for(let d=lo+1;d<=hi;d++){
  let next=[];
  for(let j=0;j<now.length;j+=2) {
   let a=now[j],b=now[j+1],q=a^((b>>>1)+((b&1)*lead));if((b&~q)!==0)throw Error('not live');
   let fixed=q&~b;
   function rec(t,bit,m,prev,first) {
    if(t===21){if(!prev||first!==((b>>>20)&1))next.push(b,m);return;}
    const f=(b&bit)?-1:Number((fixed&bit)!==0),g=prev?1-((b>>>(t-1))&1):-1;
    if(f!==1&&g!==1)rec(t+1,bit*2,m,0,t?first:0);
    if(f!==0&&g!==0)rec(t+1,bit*2,m+bit,1,t?first:1);
   }
   rec(0,1,0,0,0);
  }
  now=next;if(keep.includes(d))history[d]=next;
 }return {now,history};
}
function extension(offset,goal,maxBits=16,pair=null) {
 const P=21,m=goal-offset-1;if(m<1||m>maxBits)throw Error('unsupported width');
 let a=98307,b=1717392;
 const left=(a,b)=>((a>>>1)|((a&1)<<20))^(a|b);
 if(pair)[a,b]=pair;else for(let d=238;d>offset;--d)[a,b]=[left(a,b),a];
 const n=1<<m,mask=n-1,total=21*n;
 const seen=new Uint8Array(total),edge=new Uint8Array(total),stack=new Int32Array(total);
 const ba=Array.from({length:P},(_,t)=>(b>>>t)&1),aa=Array.from({length:P},(_,t)=>(a>>>t)&1);
 const baseNext=Array.from({length:P},(_,t)=>((t+1)%P)*n);
 const good=(t,s)=>ba[(t+1)%P]===(aa[t]^(ba[t]|(s&1)));
 const succ=(t,s,r)=>baseNext[t]+(((ba[t]+2*s) ^ (s|((s>>>1)+(r<<(m-1)))))&mask);
 let visited=0;
 for(let start=0;start<n;start++){
   if(seen[start]||!good(0,start))continue;
   let nn=1;stack[0]=start;seen[start]=1;visited++;
   while(nn>0) {
     const v=stack[nn-1],s=v&mask,t=v>>>m;
     if(edge[v]>=2){seen[v]=2;nn--;continue;}
     const r=edge[v]++,u=succ(t,s,r);
     if(!good((t+1)%P,u&mask)||seen[u]===2)continue;
     if(seen[u]===1){
       let z=nn-1;while(stack[z]!==u)--z;let cyc=Array.from(stack.slice(z,nn));
       const shift=cyc.findIndex(x=>(x>>>m)===0);cyc=cyc.slice(shift).concat(cyc.slice(0,shift));
       let pa=0n,pb=0n;
       for(let k=0;k<cyc.length;k++){let T=k%P,S=cyc[k]&mask;if(cyc[k]>>>m!==T)throw Error('phase');
         let nxt=cyc[(k+1)%cyc.length];let r=succ(T,S,0)===nxt?0:1;if(succ(T,S,r)!==nxt)throw Error('out');
         pa|=BigInt((S>>>(m-1))&1)<<BigInt(k);pb|=BigInt(r)<<BigInt(k);}
       const Q=cyc.length,K=BigInt(Q-1);let p=pa,q=pb;
       for(let d=goal;d>0;--d)[p,q]=[((p>>1n)|((p&1n)<<K))^(p|q),p];
       let rp=x=>{let y=0n;for(let k=0;k<Q;k+=7)y|=BigInt(x)<<BigInt(k);return y;};
       if(p!==rp(61)||q!==rp(85))throw Error('anchor');
       return {offset,goal,states:total,visited,outcome:'witness',period:Q,right:[pa.toString(),pb.toString()],updatedWidth:goal+3};
     }
     stack[nn++]=u;seen[u]=1;visited++;
   }
 }
 return {offset,goal,states:total,visited,outcome:'empty for this fixed pair, all temporal periods'};
}
function screen(f,h,d,goal,from,to) {let seen=new Set(), vis=0,win=null;function cls(a,b){let m=9999999999999;for(let j=0;j<3;j++){m=Math.min(m,a*2097152+b);a=(a>>>7)|((a&127)<<14);b=(b>>>7)|((b&127)<<14);}return m}
for(let i=0;i<h.length;i+=2){let a=h[i],b=h[i+1],k=cls(a,b);if(seen.has(k))continue;seen.add(k);if(seen.size<=from)continue;if(seen.size>to)break;let u=f(d,goal,18,[a,b]);vis+=u.visited;if(u.outcome==='witness'){win={...u,anchor:[a,b]};break;}}return {d,total:h.length/2,examined:Math.min(to,seen.size)-from,vis,win};}
const repeat=w=>w+(w<<7)+(w<<14);
const pairs=frontier([repeat(61),repeat(85)],0,221,[]).now;
if(pairs.length!==5448)throw Error('unexpected reachable period-21 frontier');
const result=screen(extension,pairs,221,239,0,3000);
if(result.win || result.examined!==908 || result.vis!==129529827)throw Error('unrestricted continuation mismatch');
console.log(JSON.stringify(result));
