'use strict';
// Complete traversal of the actual projective group with signed lift reconstruction.
// Primitive rows up to coordinate reflection and central sign index cyclic fibers.
function signedSpectrumInPlace(n,progress=()=>{},recoverDepth=-1){
 if(!Number.isInteger(n)||n<33||n>4000)throw Error('expected a modulus between 33 and 4000');
 const side=Math.floor(n/2)+1,capacity=side*side,words=Math.ceil(n/32),stride=words+1,tail=n%32,mask=tail?0xffffffff>>>(32-tail):0xffffffff;
 const mod=x=>(x%n+n)%n,rank=new Int32Array(capacity),rowA=new Uint16Array(capacity),rowB=new Uint16Array(capacity),rowC=new Uint16Array(capacity),rowD=new Uint16Array(capacity),mult=new Uint8Array(capacity);
 function bezout(a,b){if(!b)return [a,1,0];const [d,u,v]=bezout(b,a%b);return [d,v,u-Math.floor(a/b)*v];}
 let nr=0,projectiveRows=0;
 for(let a=0;a<side;a++)for(let b=0;b<side;b++){
  const [g,x,y]=bezout(a,b),[h,u]=bezout(g,n);if(h!==1)continue;
  const i=nr++;rank[a*side+b]=i+1;rowA[i]=a;rowB[i]=b;rowC[i]=mod(-y*u);rowD[i]=mod(x*u);
  if(mod(a*rowD[i]-b*rowC[i])!==1)throw Error('invalid primitive section');
  mult[i]=(2*a)%n&&(2*b)%n?2:1;projectiveRows+=mult[i];
 }
 let expected=n*n*n,remaining=n;for(let p=2;p<=remaining;p++)if(remaining%p===0){expected=expected/(p*p)*(p*p-1);while(remaining%p===0)remaining/=p;}
 if(2*projectiveRows*n!==expected)throw Error('projective row census');
 const adj=new Int32Array(3*nr),seg=new Int32Array(3*nr);
 function locate(a,b,c,d){a=mod(a);b=mod(b);const u=2*a>n?-1:1,v=2*b>n?-1:1,i=rank[Math.min(a,n-a)*side+Math.min(b,n-b)]-1;if(i<0)throw Error("nonprimitive row");
  return [i,mod(rowD[i]*v*c-rowC[i]*u*d),u*v];}
 for(let i=0;i<nr;i++){const a=rowA[i],b=rowB[i],c=rowC[i],d=rowD[i];
  const edges=[locate(b,-a,d,-c),locate(a,b+a,c,d+c),locate(a,b-a,c,d-c)];
  for(let j=0;j<3;j++){const [at,t,s]=edges[j];adj[3*i+j]=at;seg[3*i+j]=(t+(s<0?n:0))*words;}
 }
 const displacement=new Uint16Array(2*n*words);
 for(let e=0;e<n;e++)for(let j=0;j<words;j++){displacement[e*words+j]=(e+32*j)%n;displacement[(e+n)*words+j]=mod(e-32*j-Math.min(32,n-32*j)+1);}
 const rev=new Uint8Array(256);for(let i=1;i<256;i++)rev[i]=(rev[i>>1]>>1)|((i&1)<<7);
 function flip(x){return (rev[x&255]<<24)|(rev[(x>>>8)&255]<<16)|(rev[(x>>>16)&255]<<8)|rev[x>>>24];}
 function pop(x){x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);x=(x+(x>>>4))&0x0f0f0f0f;return Math.imul(x,0x01010101)>>>24;}
 // S interchanges the two sign-normalized top coordinates. T and its inverse keep the first coordinate.
 const rowStart=new Uint32Array(side+1);let rpos=0;
 for(let a=0;a<side;a++){rowStart[a]=rpos;while(rpos<nr&&rowA[rpos]===a)rpos++;}rowStart[side]=rpos;
 const changes=new Int32Array(side+1);
 for(let i=0;i<nr;i++){
  const a=rowA[i],b=rowB[i],j=adj[3*i];
  if(rowA[j]!==b||rowB[j]!==a||adj[3*j]!==i||rowA[adj[3*i+1]]!==a||rowA[adj[3*i+2]]!==a)throw Error('row adjacency');
  if(a<b){changes[a]++;changes[b]--;}
 }
 let active=0,maxSlots=0;for(let a=0;a<side;a++){active+=changes[a];maxSlots=Math.max(maxSlots,active);}if(active)throw Error('unbalanced crossings');
 const ball=new Uint32Array(nr*stride),count=new Uint16Array(nr),block=new Uint32Array(side*stride),bc=new Uint16Array(side);
 const where=new Int32Array(nr),savedCount=new Uint16Array(nr),free=new Int32Array(maxSlots+1),pages=[],pageRows=256;
 let used=0,freeSize=0;
 function save(j,src,off,occ){savedCount[j]=occ;if(!occ||occ===n){where[j]=-1;return;}
  const v=freeSize?free[--freeSize]:used++;if(v>=maxSlots)throw Error('crossing slot bound');
  const pg=Math.floor(v/pageRows);if(!pages[pg])pages[pg]=new Uint32Array(pageRows*stride);
  pages[pg].set(src.subarray(off,off+stride),(v%pageRows)*stride);where[j]=v;
 }
 function pad(bits,p){if(!tail){bits[p+words]=bits[p];return;}bits[p+words-1]=(bits[p+words-1]&mask)|(bits[p]<<tail);bits[p+words]=(bits[p]>>>(32-tail))|(bits[p+1]<<tail);}
 function bit(bits,row,t){return (bits[row*stride+(t>>>5)]>>>(t&31))&1;}
 function rot(bits,p,pos){const sh=pos&31,i=p+(pos>>>5);return sh?(bits[i]>>>sh)|(bits[i+1]<<(32-sh)):bits[i];}
 const [id,it]=locate(1,0,0,1);ball[id*stride+(it>>>5)]|=1<<(it&31);pad(ball,id*stride);count[id]=1;
 const pure=[],turned=[],pd=new Int16Array(n),rd=new Int16Array(n);pd.fill(-1);rd.fill(-1);
 for(let k=0;k<n;k++){pure.push(locate(1,k,0,1));turned.push(locate(0,-1,1,k));}
 const projected=[1],total=expected/2;let volume=1,depth=0;
 let missing=null;
 function complement(){
  const indices=new Uint32Array(total-volume),phases=new Uint16Array(total-volume);let length=0;
  for(let i=0;i<nr;i++)if(count[i]<n)for(let t=0;t<n;t++)if(!bit(ball,i,t)){indices[length]=i;phases[length]=t;length++;}
  return {indices,phases,length};
 }
 function physical(q){
  const out=[];for(let k=0;k<q.length;k++){
   const i=q.indices[k],t=q.phases[k],a=rowA[i],b=rowB[i],c=mod(rowC[i]+t*a),d=mod(rowD[i]+t*b);
   if(!c&&a===d&&(a===1||a===n-1))continue;
   for(let u=0;u<mult[i];u++){const M=[a,u?mod(-b):b,u?mod(-c):c,d];out.push(M,M.map(x=>mod(-x)));}
  }return out;
 }
 while(true){
  if(depth===recoverDepth)return physical(complement());
  for(let k=0;k<n;k++){if(pd[k]<0&&bit(ball,pure[k][0],pure[k][1]))pd[k]=depth;if(rd[k]<0&&bit(ball,turned[k][0],turned[k][1]))rd[k]=depth;}
  if(volume===total)break;missing=total-volume<=131072?complement():null;
  let size=0;
  for(let a=0;a<side;a++){
   const low=rowStart[a],end=rowStart[a+1];block.set(ball.subarray(low*stride,end*stride));bc.set(count.subarray(low,end));
   for(let i=low;i<end;i++){
    const b=rowB[i],v=3*i,x=adj[v],y=adj[v+1],z=adj[v+2],p=i*stride,old=bc[i-low],py=(y-low)*stride,pz=(z-low)*stride;
    let sb=ball,px=x*stride,xc=count[x],slot=-1;
    if(b<a){xc=savedCount[i];slot=where[i];if(slot>=0){sb=pages[Math.floor(slot/pageRows)];px=(slot%pageRows)*stride;}}
    else if(b===a){sb=block;px=(x-low)*stride;xc=bc[x-low];}
    if(b>a)save(x,block,(i-low)*stride,old);
    const yc=bc[y-low],zc=bc[z-low];
    if(old===n||xc===n||yc===n||zc===n){if(old!==n){ball.fill(0xffffffff,p,p+words);ball[p+words-1]=mask;pad(ball,p);}count[i]=n;}
    else if(old||xc||yc||zc){
     const sx=seg[v],sy=seg[v+1],sz=seg[v+2],rx=sx>=n*words,ry=sy>=n*words,rz=sz>=n*words,pi=(i-low)*stride;
     let occupied=0;for(let j=0;j<words;j++){
      const xw=xc?rot(sb,px,displacement[sx+j]):0,yw=rot(block,py,displacement[sy+j]),zw=rot(block,pz,displacement[sz+j]);
      const last=j===words-1,drop=last&&tail?32-tail:0;
      let w=block[pi+j]|(rx?flip(xw)>>>drop:xw)|(ry?flip(yw)>>>drop:yw)|(rz?flip(zw)>>>drop:zw);
      if(last)w&=mask;ball[p+j]=w;occupied+=pop(w);
     }
     pad(ball,p);count[i]=occupied;
    }
    if(slot>=0)free[freeSize++]=slot;size+=count[i]*mult[i];
   }
  }
  if(used!==freeSize||size<=volume||size>total)throw Error('in-place sweep '+[depth,used,freeSize,size,volume,total]);
  projected.push(size-volume);volume=size;depth++;progress(depth,volume,projected.at(-1),used,maxSlots);
 }
 const signed=projected.map(x=>2*x);signed.push(0);for(let k=0;k<n;k++){if(pd[k]<0||rd[k]<0)throw Error('unreached cyclic matrix');signed[pd[k]]--;signed[rd[k]+1]++;}
 if(!signed.at(-1))signed.pop();const D=signed.length-1,terminal=[];
 if(D===projected.length-1){
  const extra=missing?physical(missing):signedSpectrumInPlace(n,()=>{},D-1);
  for(const M of extra)terminal.push(M);
 }
 for(let k=0;k<n;k++){if(pd[k]===D)terminal.push([1,k,0,1]);if(rd[k]+1===D)terminal.push([n-1,mod(-k),0,n-1]);}
 terminal.sort((x,y)=>x[0]-y[0]||x[1]-y[1]||x[2]-y[2]||x[3]-y[3]);
 if(terminal.length!==signed[D]||new Set(terminal.map(v=>v.join())).size!==terminal.length||signed.reduce((a,b)=>a+b,0)!==2*total)throw Error('signed total');
 let fall=-1,violation=null;for(let i=1;i<signed.length;i++){if(signed[i]<signed[i-1]&&fall<0)fall=i-1;if(signed[i]>signed[i-1]&&fall>=0){violation=[fall,i-1];break;}}
 return {n,order:2*total,signed,projective:projected,translation_distances:[...pd],rotated_translation_distances:[...rd],terminal,violation};
}
if(require.main===module)console.log(JSON.stringify(signedSpectrumInPlace(Number(process.argv[2]))));module.exports={signedSpectrumInPlace};
