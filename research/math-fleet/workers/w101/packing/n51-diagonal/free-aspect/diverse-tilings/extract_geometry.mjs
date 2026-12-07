export function decodeGifFrame(bytes){
 const u16=p=>bytes[p]+(bytes[p+1]<<8);if(String.fromCharCode(...bytes.subarray(0,3))!=='GIF')throw Error('Invalid GIF');
 const W=u16(6),H=u16(8),global=bytes[10];let off=13;function table(flag){if(!(flag&128))return null;let n=1<<((flag&7)+1);const cols=[];for(let i=0;i<n;i++){cols.push((bytes[off]<<16)|(bytes[off+1]<<8)|bytes[off+2]);off+=3;}return cols;}
 const colors=table(global);function blocks(){let a=[];while(bytes[off]){const n=bytes[off++];for(let j=0;j<n;j++)a.push(bytes[off++]);}off++;return a;}
 for(;;){const tag=bytes[off++];if(tag===33){off++;blocks();continue;}if(tag!==44)throw Error('Missing GIF frame');const x=u16(off),y=u16(off+2),w=u16(off+4),h=u16(off+6),flag=bytes[off+8];off+=9;const palette=table(flag)??colors;const lzw=bytes[off++],data=blocks(),clear=1<<lzw,stop=clear+1,prefix=new Int16Array(4096),suffix=new Uint8Array(4096),stack=new Uint8Array(4097),raw=new Uint8Array(w*h);let next=stop+1,size=lzw+1,at=0,prev=-1,oldFirst=0,wrote=0;
 for(let j=0;j<clear;j++)suffix[j]=j;
 for(;;){let code=0;for(let j=0;j<size;j++,at++)code|=((data[at>>3]>>(at&7))&1)<<j;if(code===clear){next=stop+1;size=lzw+1;prev=-1;continue;}if(code===stop)break;
 const orig=code;let sp=0;if(code===next&&prev>=0){stack[sp++]=oldFirst;code=prev;}else if(code>=next)throw Error('Invalid LZW code');
 while(code>=clear){stack[sp++]=suffix[code];code=prefix[code];}oldFirst=code;stack[sp++]=code;while(sp>0){if(wrote>=raw.length)throw Error('GIF overflow');raw[wrote++]=stack[--sp];}
 if(prev>=0&&next<4096){prefix[next]=prev;suffix[next]=oldFirst;next++;if(next===(1<<size)&&size<12)size++;}prev=orig;}if(wrote!==raw.length)throw Error('GIF underflow');
 const canvas=new Uint32Array(W*H).fill(colors?.[bytes[11]]??0);const rows=[];if(flag&64){for(const [start,step]of [[0,8],[4,8],[2,4],[1,2]])for(let r=start;r<h;r+=step)rows.push(r);}else for(let r=0;r<h;r++)rows.push(r);
 for(let r=0;r<h;r++)for(let c=0;c<w;c++)canvas[(y+rows[r])*W+x+c]=palette[raw[r*w+c]];return {W,H,canvas};
 }
}

export function extractDiverse(frame,logicalW,logicalH,maxK){
 const {W,H,canvas}=frame,seen=new Uint8Array(W*H),queue=new Int32Array(W*H),boxes=[];
 for(let i=0;i<seen.length;i++){if(seen[i])continue;const color=canvas[i];let nn=1,head=0;queue[0]=i;seen[i]=1;let x0=W,x1=0,y0=H,y1=0;
 while(head<nn){const at=queue[head++],y=Math.floor(at/W),x=at-y*W;x0=Math.min(x0,x);x1=Math.max(x1,x);y0=Math.min(y0,y);y1=Math.max(y1,y);
 for(const j of [x?at-1:-1,x+1<W?at+1:-1,y?at-W:-1,y+1<H?at+W:-1])if(j>=0&&!seen[j]&&canvas[j]===color){seen[j]=1;queue[nn++]=j;}}
 const round=(v,px,g)=>Math.round(v*g/(px-1));let ax=round(x0-0.5,W,logicalW),ay=round(y0-0.5,H,logicalH),bx=round(x1+0.5,W,logicalW),by=round(y1+0.5,H,logicalH);const k=bx-ax;if(k<=0||k!==by-ay||k>maxK||ax<0||ay<0||bx>logicalW||by>logicalH||nn/((1+x1-x0)*(1+y1-y0))<0.42)continue;
 boxes.push([ax,ay,k,nn,color]);
 }
 const final=boxes.sort((a,b)=>b[3]-a[3]),tiles=[],occupied=new Uint8Array(logicalW*logicalH),counts=new Uint8Array(maxK+1);
 for(let [x,y,k] of final){let ok=true;for(let yy=y;yy<y+k;yy++)for(let xx=x;xx<x+k;xx++)if(occupied[yy*logicalW+xx])ok=false;if(!ok)continue;for(let yy=y;yy<y+k;yy++)for(let xx=x;xx<x+k;xx++)occupied[yy*logicalW+xx]=1;counts[k]++;tiles.push([tiles.length+1,x,y,k,k]);}return {tiles,missing:occupied.reduce((a,v)=>a+(v===0),0),counts:Array.from(counts.slice(1)),valid:occupied.every(v=>v)&&counts.slice(1).every(n=>n===1||n===2)};
}
