'use strict';
// Complete traversal of the actual projective group with signed lift reconstruction.
// For an odd prime, (a,b) up to the two coordinate signs indexes the phase rows.
function primeSpectrum(n,progress=()=>{}){
 if(n<37||n>4000||n%2===0)throw Error('supported large odd prime');
 for(let p=3;p*p<=n;p+=2)if(n%p===0)throw Error('modulus must be prime');
 const side=(n+1)/2,nr=side*side-1,words=Math.ceil(n/32),stride=words+1,tail=n%32,mask=0xffffffff>>>(32-tail);
 const mod=x=>(x%n+n)%n,inv=new Int32Array(n);inv[1]=1;for(let i=2;i<n;i++)inv[i]=mod(-Math.floor(n/i)*inv[n%i]);
 const rowC=new Int32Array(nr),rowD=new Int32Array(nr),mult=new Uint8Array(nr),adj=new Int32Array(3*nr),seg=new Int32Array(3*nr);
 for(let a=0;a<side;a++)for(let b=0;b<side;b++){if(!a&&!b)continue;const i=a*side+b-1;
  if(a)rowD[i]=inv[a];else rowC[i]=mod(-inv[b]);mult[i]=a&&b?2:1;}
 function locate(a,b,c,d){a=mod(a);b=mod(b);const u=2*a>n?-1:1,v=2*b>n?-1:1,i=Math.min(a,n-a)*side+Math.min(b,n-b)-1;
  return [i,mod(rowD[i]*v*c-rowC[i]*u*d),u*v];}
 for(let i=0;i<nr;i++){const a=Math.floor((i+1)/side),b=(i+1)%side,c=rowC[i],d=rowD[i];
  const edges=[locate(b,-a,d,-c),locate(a,b+a,c,d+c),locate(a,b-a,c,d-c)];
  for(let j=0;j<3;j++){const [at,t,s]=edges[j];adj[3*i+j]=at;seg[3*i+j]=(t+(s<0?n:0))*words;}
 }
 const displacement=new Uint16Array(2*n*words);
 for(let e=0;e<n;e++)for(let j=0;j<words;j++){displacement[e*words+j]=(e+32*j)%n;displacement[(e+n)*words+j]=mod(e-32*j-Math.min(32,n-32*j)+1);}
 const rev=new Uint8Array(256);for(let i=1;i<256;i++)rev[i]=(rev[i>>1]>>1)|((i&1)<<7);
 function flip(x){return (rev[x&255]<<24)|(rev[(x>>>8)&255]<<16)|(rev[(x>>>16)&255]<<8)|rev[x>>>24];}
 function pop(x){x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);x=(x+(x>>>4))&0x0f0f0f0f;return Math.imul(x,0x01010101)>>>24;}
 let ball=new Uint32Array(nr*stride),dest=new Uint32Array(nr*stride),count=new Uint16Array(nr),nextCount=new Uint16Array(nr);
 function pad(bits,p){bits[p+words-1]=(bits[p+words-1]&mask)|(bits[p]<<tail);bits[p+words]=(bits[p]>>>(32-tail))|(bits[p+1]<<tail);}
 function bit(bits,row,t){return (bits[row*stride+(t>>>5)]>>>(t&31))&1;}
 function rot(p,pos){const sh=pos&31,i=p+(pos>>>5);return sh?(ball[i]>>>sh)|(ball[i+1]<<(32-sh)):ball[i];}
 const [id,it]=locate(1,0,0,1);ball[id*stride+(it>>>5)]|=1<<(it&31);pad(ball,id*stride);count[id]=1;
 const pure=[],turned=[],pd=new Int16Array(n),rd=new Int16Array(n);pd.fill(-1);rd.fill(-1);
 for(let k=0;k<n;k++){pure.push(locate(1,k,0,1));turned.push(locate(0,-1,1,k));}
 const projected=[1],total=(n*n-1)*n/2;let volume=1,depth=0;
 while(true){
  for(let k=0;k<n;k++){if(pd[k]<0&&bit(ball,pure[k][0],pure[k][1]))pd[k]=depth;if(rd[k]<0&&bit(ball,turned[k][0],turned[k][1]))rd[k]=depth;}
  if(volume===total)break;let size=0;
  for(let i=0;i<nr;i++){const v=3*i,x=adj[v],y=adj[v+1],z=adj[v+2],p=i*stride;
   if(count[i]===n||count[x]===n||count[y]===n||count[z]===n){if(nextCount[i]!==n){dest.fill(0xffffffff,p,p+words);dest[p+words-1]=mask;pad(dest,p);}nextCount[i]=n;}
   else if(count[i]||count[x]||count[y]||count[z]){
    const px=x*stride,py=y*stride,pz=z*stride,sx=seg[v],sy=seg[v+1],sz=seg[v+2],rx=sx>=n*words,ry=sy>=n*words,rz=sz>=n*words;
    let occupied=0;for(let j=0;j<words;j++){
      const a=rot(px,displacement[sx+j]),b=rot(py,displacement[sy+j]),c=rot(pz,displacement[sz+j]),last=j===words-1,drop=last?32-tail:0;
      let w=ball[p+j]|(rx?flip(a)>>>drop:a)|(ry?flip(b)>>>drop:b)|(rz?flip(c)>>>drop:c);if(last)w&=mask;
      dest[p+j]=w;occupied+=pop(w);
    }
    pad(dest,p);nextCount[i]=occupied;
   }
   size+=nextCount[i]*mult[i];
  }
  if(size<=volume||size>total)throw Error('invalid ball '+[depth,size,volume,total]);projected.push(size-volume);volume=size;depth++;
  [ball,dest]=[dest,ball];[count,nextCount]=[nextCount,count];progress(depth,volume,projected.at(-1));
 }
 const signed=projected.map(x=>2*x);signed.push(0);for(let k=0;k<n;k++){if(pd[k]<0||rd[k]<0)throw Error('unreached cyclic matrix');signed[pd[k]]--;signed[rd[k]+1]++;}
 if(!signed.at(-1))signed.pop();const D=signed.length-1,terminal=[];
 if(D===projected.length-1)for(let i=0;i<nr;i++){if(nextCount[i]===n)continue;const a=Math.floor((i+1)/side),b=(i+1)%side;
  for(let t=0;t<n;t++)if(!bit(dest,i,t)){const c=mod(rowC[i]+t*a),d=mod(rowD[i]+t*b);if(!c&&a===d&&(a===1||a===n-1))continue;
   for(let u=0;u<mult[i];u++){const M=[a,u?mod(-b):b,u?mod(-c):c,d];terminal.push(M,M.map(v=>mod(-v)));}}
 }
 for(let k=0;k<n;k++){if(pd[k]===D)terminal.push([1,k,0,1]);if(rd[k]+1===D)terminal.push([n-1,mod(-k),0,n-1]);}
 terminal.sort((x,y)=>x[0]-y[0]||x[1]-y[1]||x[2]-y[2]||x[3]-y[3]);
 if(terminal.length!==signed[D]||new Set(terminal.map(v=>v.join())).size!==terminal.length||signed.reduce((a,b)=>a+b,0)!==2*total)throw Error('signed total');
 let fall=-1,violation=null;for(let i=1;i<signed.length;i++){if(signed[i]<signed[i-1]&&fall<0)fall=i-1;if(signed[i]>signed[i-1]&&fall>=0){violation=[fall,i-1];break;}}
 return {n,order:2*total,signed,projective:projected,translation_distances:[...pd],rotated_translation_distances:[...rd],terminal,violation};
}
if(require.main===module)console.log(JSON.stringify(primeSpectrum(Number(process.argv[2]))));module.exports={primeSpectrum};
